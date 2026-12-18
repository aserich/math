module
public import Incidence.Orbits

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


/- A finite, executable proof tree. It only supplies the bisection schedule;
all tests of the box and all rounded iterations are evaluated by reduction. -/
def low (e n : ℕ) (l : V) : V :=
  Nat.rec (motive := fun _ => V) l (fun _ x i => max (x i) (step e false x i)) n
def high (e n : ℕ) (r : V) : V :=
  Nat.rec (motive := fun _ => V) r (fun _ x i => min (x i) (step e true x i)) n

variable {x : Point} {e : ℕ} {l r : V}

theorem tighten_below (he : e ≤ Q) (hx : x ∈ Cube 15) (hf : T (readQ e) x = x)
    (hl : Valid l) (lo : point l ≤ x) (n) :
    Valid (low e n l) ∧ point (low e n l) ≤ x := by
  induction n with
  | zero => exact ⟨hl,lo⟩
  | succ n ih =>
    have hv := (step_box he ih.1).1.trans
      ((update_le v w (noise_mem (read_mem he)) (point_mem ih.1) hx ih.2).trans_eq hf)
    refine ⟨fun i => max_le (ih.1 i) (step_valid e false (low e n l) i),fun i => ?_⟩
    change readQ (max (low e n l i) _) ≤ _
    rw [readQ,Nat.cast_max,← max_div_div_right denom.le]
    exact max_le (ih.2 i) (hv i)

theorem tighten_above (he : e ≤ Q) (hx : x ∈ Cube 15) (hf : T (readQ e) x = x)
    (hr : Valid r) (hi : x ≤ point r) (n) :
    Valid (high e n r) ∧ x ≤ point (high e n r) := by
  induction n with
  | zero => exact ⟨hr,hi⟩
  | succ n ih =>
    have hv := hf.symm.trans_le ((update_le v w (noise_mem (read_mem he)) hx
      (point_mem ih.1) ih.2).trans (step_box he ih.1).2)
    refine ⟨fun i => min_le_of_left_le (ih.1 i),fun i => ?_⟩
    change _ ≤ readQ (min (high e n r i) _)
    rw [readQ,Nat.cast_min,← min_div_div_right denom.le]
    exact le_min (ih.2 i) (hv i)

def narrow (r : V) : Bool :=
  (List.finRange 15).all fun i => i == 0 || decide (125 * r i < Q)

theorem narrow_value (he : e ≤ Q) (hx : x ∈ Cube 15) (hf : T (readQ e) x = x)
    (hi : x ≤ point r) (hc : narrow r = true) : G (readQ e) x = 0 := by
  refine decoded (decode (read_mem he) hx hf ?_) _
  intro i hi0
  have hh : 125 * r i < Q := by
    have := List.all_eq_true.mp hc i (by simp)
    simpa [hi0] using this
  refine (mul_le_mul_of_nonneg_left (hi i) (by norm_num : (0:ℝ) ≤ 125)).trans_lt ?_
  rw [point,readQ,← mul_div_assoc,div_lt_iff₀ denom,one_mul]
  exact_mod_cast hh

def branch (i : Edge) (a : ℕ) (q : V) : V :=
  fun j => if orbit j = orbit i then min a Q else q j

theorem branch_valid (i a) (hv : Valid l) : Valid (branch i a l) := by
  intro j
  unfold branch
  split
  · exact min_le_right _ _
  exact hv j

theorem cover (he : 0 < readQ e) (hx : x ∈ Cube 15) (hf : T (readQ e) x = x)
    (lo : point l ≤ x) (hi : x ≤ point r) (i a) :
    x ≤ point (branch i a r) ∨ point (branch i a l) ≤ x := by
  rcases le_total (x i) (readQ (min a Q)) with h|h
  · left; intro j
    unfold point branch
    split
    · next hj => exact (coalesce he hx hf _ _ hj).trans_le h
    exact hi j
  right; intro j
  unfold point branch
  split
  · next hj => exact h.trans_eq (coalesce he hx hf _ _ hj).symm
  exact lo j


inductive Certificate where
  | void (n : ℕ) (j : Edge)
  | small (n : ℕ)
  | negative (n : ℕ)
  | cut (n : ℕ) (i : Edge) (a : ℕ) (left right : Certificate)

def test (e : ℕ) : Certificate → V → V → Bool :=
  Certificate.rec (motive := fun _ => V → V → Bool)
    (fun n j l r => decide (high e n r j < low e n l j))
    (fun n _ r => narrow (high e n r))
    (fun n l r => Nat.ble (totalQ e true (high e n r) (low e n l)) (3 * Q^7))
    (fun n i a _ _ s t l r =>
      let L := low e n l
      let U := high e n r
      s L (branch i a U) && t (branch i a L) U)

theorem certify (he : e ≤ Q) (hp : 0 < readQ e)
    (hx : x ∈ Cube 15) (hf : T (readQ e) x = x) (t : Certificate)
    (hl : Valid l) (hr : Valid r) (lo : point l ≤ x) (hi : x ≤ point r)
    (h : test e t l r = true) : G (readQ e) x ≤ 0 := by
  induction t generalizing l r with
  | void n j =>
    have hu := (tighten_below he hx hf hl lo n).2.trans (tighten_above he hx hf hr hi n).2
    exact False.elim ((not_lt.mpr (read_le.mp (hu j))) (of_decide_eq_true h))
  | small n => exact (narrow_value he hx hf (tighten_above he hx hf hr hi n).2 h).le
  | negative n =>
    obtain ⟨hl',lo'⟩ := tighten_below he hx hf hl lo n
    obtain ⟨hr',hi'⟩ := tighten_above he hx hf hr hi n
    exact bad_box he hl' hr' lo' hi' (Nat.le_of_ble_eq_true h)
  | cut n i a s t ih₁ ih₂ =>
    obtain ⟨hl',lo'⟩ := tighten_below he hx hf hl lo n
    obtain ⟨hr',hi'⟩ := tighten_above he hx hf hr hi n
    change (test e s (low e n l) (branch i a (high e n r)) &&
      test e t (branch i a (low e n l)) (high e n r)) = true at h
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
    rcases cover hp hx hf lo' hi' i a with c|c
    · exact ih₁ hl' (branch_valid i a hr') lo' c hs
    exact ih₂ (branch_valid i a hl') hr' c hi' ht

theorem upper_entropy (he : e ≤ Q) (hp : 0 < readQ e) (t : Certificate)
    (h : test e t (fun _ => 0) (fun _ => Q) = true) : F (readQ e) ≤ 0 := by
  obtain ⟨x,hx,hf,hg⟩ := (formula (read_mem he)).1.1
  rw [← hg]
  exact certify he hp hx hf t (fun _ => Nat.zero_le _) (fun _ => le_rfl)
    (fun i => by simpa [point,readQ] using hx.1 i)
    (fun i => by simpa [point,first] using hx.2 i) h
end Codes.BEC.AR4JA
