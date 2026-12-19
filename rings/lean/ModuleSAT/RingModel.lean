module
public import ModuleSAT.TreeStatement
public import ModuleSAT.ExtremalStatement

@[expose] public section
namespace ModuleSAT.FiniteRing
open Filter Topology
noncomputable section

variable {R : Type} [CommRing R] [Fintype R] (P Q : Dist R) (k : ℕ)

/-- Assumption (A2) in the product-coefficient model. -/
def A2 : Prop :=
  ¬∃ z : R, ∀ a : Fin k → R, (∀ i, 0 < P (a i)) → ∀ b, 0 < Q b →
    ∑ i, a i * z = b

/-- Each ordered sample of distinct addresses with the same underlying set
    has the same probability. The coefficients are independent of the addresses. -/
def probability (n : ℕ) [NeZero n] (m : ℕ) : ℝ :=
  let row := given ((iid P k).prod (iid (Dist.uniform (Fin n)) k))
    (fun r => Function.Injective r.2)
  (iid row m).E fun Z => chance (iid Q m) fun b =>
    ∃ x : Fin n → R, ∀ e, ∑ i, (Z e).1 i * x ((Z e).2 i) = b e

def maps := P.image AddMonoidHom.mulLeft
def beta := (k:ℝ) * Statement.threshold (maps P) Q k

open scoped Classical in
def alpha : ℝ :=
  if h : ∃ l, First (maps P) Q k l then 1 - 1/(Nat.find h:ℝ) else 1

theorem alpha_first {l : ℕ} (h : First (maps P) Q k l) :
    alpha P Q k = 1 - 1/(l:ℝ) := by
  classical
  have hh : ∃ j, First (maps P) Q k j := ⟨l,h⟩
  have he : Nat.find hh = l := le_antisymm (Nat.find_min' hh h)
    (le_of_not_gt (fun hl => h.2 _ hl (Nat.find_spec hh).1))
  simp [alpha,hh,he]

theorem alpha_one : alpha P Q k = 1 ↔ ¬∃ l, First (maps P) Q k l := by
  constructor
  · rintro he ⟨l,h⟩
    rw [alpha_first P Q k h] at he
    exact (sub_lt_self (1:ℝ) (one_div_pos.mpr (Nat.cast_pos.mpr h.bounds.1))).ne he
  intro h
  simp [alpha,h]

theorem no_constant : A2 P Q k ↔ ∀ z, targets (maps P) Q k z ≠ ⊥ := by
  have he (z : R) : targets (maps P) Q k z = ⊥ ↔
      ∀ a : Fin k → R, (∀ i, 0 < P (a i)) → ∀ b, 0 < Q b → ∑ i, a i * z = b := by
    rw [← le_bot_iff,targets_le]
    constructor
    · intro h a ha b hb
      have hh := h (fun i => AddMonoidHom.mulLeft (a i))
        (iid_positive.mpr fun i => image_pos.mpr ⟨_,ha i,rfl⟩) b hb
      exact (sub_eq_zero.mp (AddSubgroup.mem_bot.mp hh)).symm
    intro h a ha b hb
    choose r hr he using fun i => image_pos.mp (iid_positive.mp ha i)
    rw [AddSubgroup.mem_bot,sub_eq_zero,← h r hr b hb]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun f : R →+ R => f z) (he i)
  simp only [A2,ne_eq,he,not_exists]

theorem positive (hk : 3 ≤ k) (hc : A2 P Q k) :
    0 < Statement.threshold (maps P) Q k ↔ alpha P Q k = 1 := by
  classical
  rw [Statement.threshold_eq,critical_positive ((no_constant P Q k).mp hc) hk,alpha_one,
    first_iff (by omega : 2 ≤ k),not_not]

theorem map_given {X Y : Type} [Fintype X] [Fintype Y]
    (p : Dist X) (f : X → Y) (H : Y → Prop) :
    (given p (fun x => H (f x))).image f = given (p.image f) H := by
  have he : chance (p.image f) H = chance p (fun x => H (f x)) := Dist.image_E _ _ _
  by_cases h : 0 < chance (p.image f) H
  · apply Dist.ext_E
    intro g
    rw [Dist.image_E]
    apply mul_left_cancel₀ h.ne'
    rw [given_E h,he,given_E (he ▸ h : 0 < chance p (fun x => H (f x))),Dist.image_E]
  have hn : ¬0 < chance p (fun x => H (f x)) := he ▸ h
  rw [given,dite_eq_right hn,given,dite_eq_right h]

theorem probability_eq (n : ℕ) [NeZero n] (m : ℕ) :
    probability P Q k n m = Statement.probability (maps P) Q k n m := by
  let f : (Config R k × Config (Fin n) k) → Row R R k n :=
    fun r => (AddMonoidHom.mulLeft ∘ r.1,r.2)
  have he : ((iid P k).prod (iid (Dist.uniform (Fin n)) k)).image f =
      (iid (maps P) k).prod (iid (Dist.uniform (Fin n)) k) := by
    apply Dist.ext_E
    intro g
    rw [Dist.image_E,Dist.prod_E,Dist.prod_E,maps,← iid_map]
  unfold Statement.probability Statement.sampleLaw
  rw [← he,← map_given,← iid_map]
  rfl

end
end ModuleSAT.FiniteRing
