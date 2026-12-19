module
public import Transfer.Symmetric
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Consolidate parallel items onto a representative with maximum usage.
No demand, endpoint or incidence field is changed. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}

def Pairs (ends : P → Finset I) (w : P → ℝ) : Prop := ∀ p, 0 < w p → (ends p).card = 2

def Simple (ends : P → Finset I) (w : P → ℝ) : Prop :=
  ∀ p q, 0 < w p → 0 < w q → ends p = ends q → p = q

omit [Fintype P] [DecidableEq I] in
theorem Simple.weaken {w' : P → ℝ} (s : Simple ends w) (h : ∀ p, w' p ≤ w p) :
    Simple ends w' := fun p q a b => s p q (a.trans_le (h p)) (b.trans_le (h q))

omit [Fintype P] [DecidableEq I] in
theorem Pairs.weaken {u : P → ℝ} (pair : Pairs ends w) (h : ∀ p, u p ≤ w p) :
    Pairs ends u := fun p hp => pair p (hp.trans_le (h p))

omit [Fintype P] [DecidableEq I] in
theorem Pairs.same (pair : Pairs ends w) {p q : P} (hp : 0 < w p) (hq : 0 < w q) (sub : ends p ⊆ ends q) :
    ends p = ends q := eq_of_subset_of_card_le sub (by rw [pair p hp,pair q hq])

theorem representatives (ends : P → Finset I) (x : P → ℝ) :
    ∃ r : P → P, (∀ p, ends (r p) = ends p) ∧ (∀ p, x p ≤ x (r p)) ∧
      ∀ p q, ends p = ends q → r p = r q := by
  let T (p : P) := univ.filter (fun q => ends q = ends p)
  have he (p : P) : (T p).Nonempty := ⟨p,by simp [T]⟩
  let r (p : P) := Classical.choose ((T p).exists_max_image x (he p))
  have hr (p : P) : r p ∈ T p ∧ ∀ q ∈ T p, x q ≤ x (r p) :=
    Classical.choose_spec ((T p).exists_max_image x (he p))
  refine ⟨r,fun p => (mem_filter.mp (hr p).1).2,
    fun p => (hr p).2 p (by simp [T]),?_⟩
  intro p q eq
  have ht : T p = T q := by simp [T,eq]
  unfold r
  congr 1
  rw [ht]

theorem consolidate [DecidableEq P] (ends : P → Finset I) (x : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    ∃ u : P → ℝ, (∀ p, 0 ≤ u p) ∧ Simple ends u ∧ (Pairs ends w → Pairs ends u) ∧
      (∀ U, mass ends u U = mass ends w U) ∧
      (∑ p, x p*w p) ≤ ∑ p, x p*u p := by
  obtain ⟨r,hr,hx,he⟩ := representatives ends x
  let u := fun p => ∑ q, if r q = p then w q else 0
  have pos (p) (hp : 0 < u p) : ∃ q, r q = p := by
    by_contra! h
    simp [u,h] at hp
  have eq (f : P → ℝ) : ∑ p, f p * u p = ∑ q, f (r q) * w q := by
    unfold u
    simp_rw [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp
  refine ⟨u,fun p => sum_nonneg (fun _ _ => by split <;> simp [hw]),?_,?_,?_,?_⟩
  · intro p q hp hq hs
    obtain ⟨a,rfl⟩ := pos p hp
    obtain ⟨b,rfl⟩ := pos q hq
    exact he _ _ (by simpa only [hr] using hs)
  · intro pair p hp
    by_contra hn
    apply (not_lt_of_ge (show u p ≤ 0 from ?_)) hp
    apply sum_nonpos
    intro q _
    split
    · next eq =>
      apply not_lt.mp
      intro hq
      exact hn (by rw [← eq,hr,pair q hq])
    · exact le_rfl
  · intro U
    simpa [mass,ite_mul,hr] using eq (fun p => if ends p ⊆ U then 1 else 0)
  · rw [eq]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hx p) (hw p)

end
end Transfer.Short
