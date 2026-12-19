module

public import OddSpin.Literal

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
Independent trial tuples built from all positions of the table.
Mixed table values at adjacent steps share the other input law exactly.
-/

variable {ms : List ℝ} {p : ℕ}

def fixed {X : Type} : (ms : List ℝ) → X → Tree X ms
  | [], x => x
  | _::ms, x => Law.point (fixed ms x)

abbrev Trials (ms : List ℝ) (p : ℕ) := Fin p → Bundle ms BitMean

def assemble (x : Trials ms p) : List (Fin p) → Bundle ms (Inputs p)
  | [] => Law.point (fixed ms (fun _ => ⟨0,by norm_num⟩ : Inputs p))
  | i::l => pair (write i) (assemble x l) (signBit (x i))

lemma assemble_congr (x y : Trials ms p) (l : List (Fin p)) (hc : ∀ i ∈ l, x i = y i) :
    assemble x l = assemble y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [assemble,assemble,hc i (by simp),ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))]

lemma assemble_perm (x : Trials ms p) {l r : List (Fin p)} (h : l.Perm r) :
    assemble x l = assemble x r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [assemble,assemble,ih]
  | swap i j l =>
    by_cases h : i = j
    · subst j; rfl
    simp only [assemble]
    exact pair_swap _ _ (writes_commute h) _ _ _
  | trans _ _ ha hb => exact ha.trans hb

def mix (x q : Trials ms p) (k : ℕ) : Trials ms p :=
  fun i => if i.val < k then q i else x i

def others (x q : Trials ms p) (i : Fin p) :=
  assemble (mix x q i.val) ((List.finRange p).erase i)

def energy (W : Table p) (x : Trials ms p) :=
  H W (assemble x (List.finRange p))

theorem replace_current (x q : Trials ms p) (i : Fin p) :
    assemble (mix x q i.val) (List.finRange p) =
      pair (write i) (others x q i) (signBit (x i)) := by
  rw [assemble_perm _ (List.perm_cons_erase (List.mem_finRange i)),assemble]
  simp [mix,others]

theorem replace_next (x q : Trials ms p) (i : Fin p) :
    assemble (mix x q (i.val+1)) (List.finRange p) =
      pair (write i) (others x q i) (signBit (q i)) := by
  rw [assemble_perm _ (List.perm_cons_erase (List.mem_finRange i)),assemble]
  have h : assemble (mix x q (i.val+1)) ((List.finRange p).erase i) = others x q i := by
    refine assemble_congr _ _ _ (fun j hj => ?_)
    rw [(List.nodup_finRange p).erase_eq_filter] at hj
    have hn : j ≠ i := by simpa using (List.mem_filter.mp hj).2
    have hne : j.val ≠ i.val := fun e => hn (Fin.ext e)
    simp only [mix,show j.val < i.val+1 ↔ j.val < i.val by omega]
  rw [h]
  simp [mix]

def legal (W : Table p) (hw : ∀ t, 0 < W t) (x q : Trials ms p) (i : Fin p) : Bundle ms ℝ :=
  outgoing W hw i (others x q i)

theorem signed_table_step (ho : ordered ms) (W : Table p) (hw : ∀ t, 0 < W t)
    (x q : Trials ms p) (i : Fin p) :
    energy W (mix x q i.val) - energy W (mix x q (i.val+1)) =
      cost ms (legal W hw x q i) (x i) - cost ms (legal W hw x q i) (q i) := by
  unfold energy
  rw [replace_current,replace_next]
  exact one_position ho _ hw _ _ _ _

theorem signed_table_secant (ho : ordered ms) (W : Table p) (hw : ∀ t, 0 < W t)
    (x q : Trials ms p) :
    energy W x - energy W q = ∑ i : Fin p,
      (cost ms (legal W hw x q i) (x i) - cost ms (legal W hw x q i) (q i)) := by
  have h0 : mix x q 0 = x := funext fun i => by simp [mix]
  have hp : mix x q p = q := funext fun i => by simp [mix,i.isLt]
  simp_rw [← signed_table_step ho W hw x q]
  rw [Fin.sum_univ_eq_sum_range (fun k => energy W (mix x q k)-energy W (mix x q (k+1))) p,
    Finset.sum_range_sub',h0,hp]

end
end OddSpin.Boolean
