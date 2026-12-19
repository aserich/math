module

public import Capacity.Fixed

/-! Every subset of users supplies an actual fixed point. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD

theorem pi_pure {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    [∀ i,Fintype (U i)] (f : ∀ i,U i) :
    pi (fun i ↦ pure (f i)) = pure f := by
  apply ext_prod
  intro g
  rw [pi_E_prod, pure_E]
  exact Fintype.prod_congr _ _ fun i ↦ pure_E _ _

end FD

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (S : Finset ι)

def mask : Messages ι := fun i _ ↦ Ch.see (fun a : B₂ ↦ if i ∈ S then 0 else a)

omit [Fintype ι] in
theorem mask_blind {i : ι} (h : i ∈ S) (q : Bool) : mask S i q ≤ Ch.null B₂ := by
  simp only [mask,h,ite_true]
  exact ⟨fun _ ↦ FD.pure (0:B₂),fun _ ↦ (FD.bind_const _ _).symm⟩

omit [Fintype ι] in
theorem mask_full {i : ι} (h : i ∉ S) (q : Bool) : mask S i q = Ch.full B₂ := by
  simp only [mask,h,ite_false]; rfl

theorem mask_punct {i : ι} (h : i ∈ S) : 1 ≤ (P.send Q (mask S) i false).Z := by
  have he : (mask S i false).Z = 1 :=
    le_antisymm (Ch.Z_range _).2 (Ch.Z_null.symm.trans_le (Ch.Z_anti (mask_blind S h _)))
  rw [send_punct,hide_Z,he,one_pow]

theorem mask_perfect {i : ι} (h : i ∉ S) (b : Bool) :
    Ch.full B₂ ≤ P.send Q (mask S) i b := by
  apply Ch.perfect
  apply (P.send_Z Q _ i b).trans
  rw [mask_full S h,Ch.Z_full]
  norm_num

theorem mask_fixed :
    similar (mask S) (receive (P.send Q (mask S))) := by
  constructor
  · intro i b
    by_cases h : i ∈ S
    · exact (mask_blind S h _).trans (Ch.null_le _)
    rw [mask_full S h]
    exact Row.perfect (P.mask_perfect Q S h) b
  intro i b
  by_cases h : i ∈ S
  · exact (Ch.blind _ ((P.mask_punct Q S h).trans (Row.lower _ false b))).trans (Ch.null_le _)
  rw [mask_full S h]
  exact Ch.le_full _

def point : P.Fixed Q :=
  ⟨P.send Q (mask S),mask S,⟨le_rfl,le_rfl⟩,P.mask_fixed Q S⟩

theorem row_mask {i : ι} (h : i ∈ S) : Row.cost (P.send Q (mask S) i) = 1 :=
  Ch.residual_one _ (Ch.blind _ ((P.mask_punct Q S h).trans
    (Ch.Z_check_low (Row.incoming (P.send Q (mask S) i)) (false,0))))

theorem mask_V : P.V (P.send Q (mask S)) = ∑ i ∈ S,(P.n i:ℝ) := by
  have he : (∑ i ∈ S,(P.n i:ℝ)) = ∑ i, if i ∈ S then (P.n i:ℝ) else 0 := by
    rw [← sum_filter];simp
  rw [he,V]
  apply Fintype.sum_congr
  intro i
  by_cases hi : i ∈ S
  · rw [row_mask P Q S hi,ite_eq_left hi,mul_one]
  rw [Row.cost_perfect (P.mask_perfect Q S hi),ite_eq_right hi,mul_zero]

theorem mask_U : P.U (mask S) (P.send Q (mask S)) = 0 := by
  have he (i : ι) (q : Bool) :
      (mask S i q).gain fair (P.send Q (mask S) i q) ≤ 0 := by
    by_cases hi : i ∈ S
    · exact (Ch.gain_mono _ (mask_blind S hi _) _).trans_eq (Ch.null_gain _ _)
    have h := Ch.residual_zero _ (P.mask_perfect Q S hi q)
    rw [Ch.residual] at h
    rw [Ch.gain]
    exact sub_nonpos.mpr ((Ch.info_le fair _).trans_eq (sub_eq_zero.mp h))
  unfold U weigh
  simp only [fun i q ↦ le_antisymm (he i q) (Ch.gain_nonneg _ _ _),sum_const_zero,mul_zero]

omit [Fintype ι] in
theorem mask_h (i : ι) : P.h (mask S) i = if i ∈ S then 1 else 0 := by
  unfold h
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    apply Ch.residual_one _ (Ch.blind _ ?_)
    have he : (mask S i false).Z = 1 := le_antisymm (Ch.Z_range _).2
      (Ch.Z_null.symm.trans_le (Ch.Z_anti (mask_blind S hi _)))
    rw [P.punct_Z,he,one_pow]
  rw [ite_eq_right hi,mask_full S hi]
  apply Ch.residual_zero _ (Ch.perfect _ ?_)
  rw [P.punct_Z,Ch.Z_full,zero_pow (NeZero.ne _)]

def revealed (u : P.Visible) (j : P.VPort) : B₂ :=
  if j.1.1 ∈ S then 0 else u j.1

theorem mask_observation :
    Ch.all (Ch.input P.read (P.feedV (mask S))) = Ch.see (P.revealed S) := by
  exact congrArg (fun k : P.Visible → FD (P.VPort → B₂) ↦ Ch.mk (P.VPort → B₂) k)
    (funext fun u ↦ FD.pi_pure (P.revealed S u))

theorem equivalent_reveal : similar (Ch.see (P.revealed S)) (Ch.see (P.other S)) := by
  constructor
  · apply Ch.see_of (fun z j ↦ if h : j.1.1 ∈ S then 0 else z ⟨j.1,h⟩)
    intro a
    funext j
    by_cases h : j.1.1 ∈ S <;> simp [h,revealed,other]
  · apply Ch.see_of (fun z j ↦ z (j.1,0))
    intro a
    funext j
    simp [other,revealed,j.property]

theorem mask_G :
    P.G Q (mask S) = (∑ i ∈ S,(P.n i:ℝ)) - P.I Q S := by
  have h := P.equivalent_reveal S
  have hi : (P.seen Q (mask S)).info P.prior =
      (Q.pair (Ch.see (P.other S))).info P.prior := by
    unfold seen Ch.held
    rw [mask_observation]
    exact Ch.agree_info _ ⟨Ch.pair_mono le_rfl h.1,Ch.pair_mono le_rfl h.2⟩
  have he : (∑ i ∈ S,(P.n i:ℝ)) = ∑ i, if i ∈ S then (P.n i:ℝ) else 0 := by
    rw [← sum_filter];simp
  rw [G,Ch.residual,hi,prior_ent,I,Ch.gain,Ch.info_see,prior_other_ent,
    Ch.info_swap,he]
  have hh : (∑ i,(P.n i:ℝ)) = (∑ i, if i ∈ S then (P.n i:ℝ) else 0) +
      (∑ i, if i ∈ S then 0 else (P.n i:ℝ)) := by
    rw [← sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    split <;> simp
  rw [hh]
  ring

theorem mask_R : P.R Q (mask S) =
    P.H₀ - (∑ i ∈ S,(P.k i:ℝ)) - ((∑ i ∈ S,(P.n i:ℝ)) - P.I Q S) := by
  rw [site_identity,mask_G]
  have he : (∑ i,(P.k i:ℝ)*P.h (mask S) i) = ∑ i ∈ S,(P.k i:ℝ) := by
    simp only [mask_h,mul_ite,mul_one,mul_zero,← sum_filter]
    simp
  rw [he]
  ring

theorem point_cost : P.Ψ Q (P.point Q S) = P.H₀ + P.slack Q S := by
  change P.R Q (mask S) + P.V (P.send Q (mask S)) - P.U (mask S) (P.send Q (mask S)) = _
  rw [mask_R,mask_V,mask_U,slack]
  ring

end Layout
end
end Capacity

