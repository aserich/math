module
public import Cycles.SpinLimit

@[expose] public section
namespace Cycles.Match
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


/- A coupling of independent uniform marks with different types at the
   different variables. Exchange only the coordinates on the two balls. -/
variable {I J : Type} {S : Finset I} {T : Finset J} {R : I → J → Prop}
    {X : I → Type} {Y : J → Type}
    (m : Match S T R) (e : ∀ ⦃i j⦄, R i j → X i ≃ Y j)
include m

def replaceCoord (x : ∀ i, X i) (y : ∀ j, Y j) (i : I) : X i :=
  if h : i ∈ S then
    (e (m.rel_equiv ⟨i,h⟩)).symm (y (m.equiv ⟨i,h⟩))
  else x i

theorem replaceCoord_at (x : ∀ i, X i) (y : ∀ j, Y j) {i j} (h : R i j) :
    m.replaceCoord e x y i = (e h).symm (y j) := by
  unfold replaceCoord
  rw [dite_eq_left (m.src h)]
  have same {k l : J} (u : R i k) (v : R i l) :
      (e u).symm (y k) = (e v).symm (y l) := by
    obtain rfl := m.uniq u v
    rfl
  exact same _ _

def exchange (z : (∀ i, X i) × (∀ j, Y j)) : (∀ i, X i) × (∀ j, Y j) :=
  (m.replaceCoord e z.1 z.2,m.symm.replaceCoord (fun _ _ h => (e h).symm) z.2 z.1)

theorem exchange_at (z : (∀ i, X i) × (∀ j, Y j)) {i j} (h : R i j) :
    (m.exchange e z).2 j = e h (z.1 i) :=
  m.symm.replaceCoord_at (fun _ _ h' => (e h').symm) _ _ h

theorem exchange_inv : Function.Involutive (m.exchange e) := by
  intro z
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S
    · obtain ⟨j,h⟩ := m.fwd i hi
      change m.replaceCoord e _ _ i = _
      rw [m.replaceCoord_at e _ _ h,m.exchange_at e z h,Equiv.symm_apply_apply]
    · simp [exchange, replaceCoord, hi]
  · funext j
    by_cases hj : j ∈ T
    · obtain ⟨i,h⟩ := m.rev j hj
      rw [m.exchange_at e _ h]
      change e h (m.replaceCoord e _ _ i) = _
      rw [m.replaceCoord_at e _ _ h,Equiv.apply_symm_apply]
    · simp [exchange, replaceCoord, hj]

variable [Fintype I] [Fintype J] [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]

theorem uniform_fibers (f : (∀ i, X i) → ℝ) (g : (∀ j, Y j) → ℝ)
    (h : ∀ x y, (∀ ⦃i j⦄, ∀ h : R i j, y j = e h (x i)) → f x = g y) :
    (Dist.uniform _).E f = (Dist.uniform _).E g := by
  let a := (m.exchange_inv e).toPerm
  have he := Dist.uniform_comp a (fun z => g z.2)
  have heq : (fun z => g z.2) ∘ a = (fun z => f z.1) := by
    funext z
    exact (h z.1 (m.exchange e z).2 (fun _ _ h' => m.exchange_at e z h')).symm
  rw [heq] at he
  rw [Dist.uniform_E,Dist.uniform_E,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.cast_mul] at he
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  rw [Dist.uniform_E,Dist.uniform_E]
  have hx : 0 < (Fintype.card (∀ i, X i) : ℝ) := by positivity
  have hy : 0 < (Fintype.card (∀ j, Y j) : ℝ) := by positivity
  rwa [div_eq_div_iff hx.ne' hy.ne',mul_comm, mul_comm _ (Fintype.card (∀ i, X i) : ℝ),
    ← div_left_inj₀ (mul_pos hx hy).ne']

end
end Cycles.Match
