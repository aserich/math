module

public import Capacity.Shortening

/-! Equality with binary-variable sum-product, with one observation
factor per visible batch. The equality is division-free. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace BP
variable {R E I : Type} [CommSemiring R] [Fintype E] [DecidableEq E] [Fintype I]

/-- At each bit combine its unary weight and all its available parity replies. -/
def variableWeight (e : I → E) (u : E → B₂ → R) (m : I → B₂ → R) (j : E) (b : B₂) :=
  u j b * ∏ i with e i = j,m i b

/-- The factor-to-bit message omits the bit's own incoming weight. -/
def observe (L : (E → B₂) → R) (v : E → B₂ → R) (j : E) (b : B₂) :=
  ∑ a, if a j = b then L a * ∏ k ∈ univ.erase j,v k (a k) else 0

/-- I includes precisely the available parity replies: all for a belief,
all except the outgoing incidence for a message back to a parity check. -/
theorem binary_rule (e : I → E) (L : (E → B₂) → R) (u : E → B₂ → R) (m : I → B₂ → R)
    (j : E) (b : B₂) :
    rawSite (fun a ↦ a j) (fun i a ↦ a (e i)) (fun a ↦ L a * ∏ k,u k (a k)) m b =
      variableWeight e u m j b * observe L (variableWeight e u m) j b := by
  unfold rawSite observe
  rw [mul_sum]
  apply Fintype.sum_congr
  intro a
  by_cases h : a j = b
  · rw [ite_eq_left h,ite_eq_left h,← h]
    have he : (∏ k,variableWeight e u m k (a k)) =
        (∏ k,u k (a k)) * ∏ i,m i (a (e i)) := by
      unfold variableWeight
      rw [prod_mul_distrib]
      congr 1
      refine Eq.trans ?_ (Finset.prod_fiberwise univ e (fun i ↦ m i (a (e i))))
      apply Fintype.prod_congr
      intro k
      apply prod_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    rw [mul_assoc,← he,← mul_prod_erase _ (fun k ↦ variableWeight e u m k (a k)) (mem_univ j)]
    exact mul_left_comm _ _ _
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem single_rule (L : B₂ → R) (m : I → B₂ → R) (b : B₂) :
    rawSite id (fun _ ↦ id) L m b = L b * ∏ i,m i b := by
  simp [rawSite]

end BP

namespace Net.Code
variable {ι R : Type} [CommSemiring R] {N : Net ι} {M : ι → ℕ} (C : N.Code M)

def unary (l : N.Loc) (j : N.P.Coord) (b : B₂) : R := by
  classical
  exact if (l,Sum.inl j.2) ∈ (C.gen j.1).pins → b = (C.d l).1 j then 1 else 0

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem factor_unary (L : N.Inputs R) (l : N.Loc) (v : N.P.Visible) :
    N.screen C.side L l v = L l v * ∏ j,C.unary l j (v j) := by
  classical
  let P := fun j : N.P.Coord ↦ (l,Sum.inl j.2) ∈ (C.gen j.1).pins → v j = (C.d l).1 j
  have he : C.side.visible l v = true ↔ ∀ j,P j := by
    simp only [side,Reveal.allow,decide_eq_true_eq,reveal,shortening,funext_iff]
    apply forall_congr'
    intro j
    by_cases h : (l,Sum.inl j.2) ∈ (C.gen j.1).pins <;> simp [P,h]
  by_cases h : ∀ j,P j
  · have hu : ∀ j,C.unary (R:=R) l j (v j) = 1 := fun j ↦ ite_eq_left (h j)
    simp [screen,he.mpr h,hu]
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hz : (∏ k,C.unary (R:=R) l k (v k)) = 0 := prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [screen,ite_eq_right (mt he.mp h),hz,mul_zero]


variable (norm : (B₂ → R) → B₂ → R) (L : N.Inputs R) (y : N.Mail R)
    (l : N.Loc) (j : N.P.VPort)

/-- Compute a variable-to-check message or a final belief by an ordinary
variable pass, followed by one factor pass and one variable product. -/
def localPass {I : Type} [Fintype I] (ports : I → N.P.VPort) :=
  let v := BP.variableWeight (fun k ↦ (ports k).1) (C.unary l)
    (fun k ↦ y l (ports k).1.1 true ((ports k).1.2,(ports k).2))
  norm fun b ↦ v j.1 b * BP.observe (L l) v j.1 b

theorem localPass_eq {I : Type} [Fintype I] (ports : I → N.P.VPort) :
    norm (BP.rawSite (N.P.read j) (fun k ↦ N.P.read (ports k)) (N.screen C.side L l)
      fun k ↦ y l (ports k).1.1 true ((ports k).1.2,(ports k).2)) =
      C.localPass norm L y l j ports := by
  rw [funext (C.factor_unary L l)]
  exact congrArg norm (funext fun b ↦ BP.binary_rule (fun k ↦ (ports k).1) (L l)
    (C.unary l) (fun k ↦ y l (ports k).1.1 true ((ports k).1.2,(ports k).2)) j.1 b)

theorem message_rule :
    N.visibleMsg norm (N.screen C.side L) y l j =
      C.localPass norm L y l j (fun k : {k : N.P.VPort // k ≠ j} ↦ k.val) :=
  C.localPass_eq norm L y l j _

theorem belief_rule :
    N.fullVisible norm (N.screen C.side L) y l j = C.localPass norm L y l j id :=
  C.localPass_eq norm L y l j id

end Net.Code
end
end Capacity

