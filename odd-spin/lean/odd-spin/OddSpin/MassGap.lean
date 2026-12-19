module
public import OddSpin.MassSlope

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section

/-! # Uniqueness of the split mass, including the endpoints -/

variable {k : ℕ} {v c q : ℝ}

def half (r s : Coeff) : Coeff :=
  ⟨(r.val+s.val)/2,by constructor <;> linarith [r.property.1,r.property.2,s.property.1,s.property.2]⟩

theorem midpoint (k : ℕ) (hc : 0 ≤ c) (r s : Coeff) (q : ℝ) :
    stepCost k c (half r s) q ≤ (stepCost k c r q + stepCost k c s q)/2 := by
  let v := c*q^k
  have h := step_convex (stair_ref r v) (stair_ref s v) hc (r:=1/2) (s:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have he : mix (1/2) (1/2) (reference r v) (reference s v) = reference (half r s) v := by
    ext t
    simp only [mix,reference,half]
    split <;> ring
  rw [he,← site_step hc (CDF.reference _ _) (stair_ref _ _),
    ← site_step hc (CDF.reference r _) (stair_ref _ _),
    ← site_step hc (CDF.reference s _) (stair_ref _ _)] at h
  unfold stepCost
  rw [show (half r s).val = (r.val+s.val)/2 by rfl]
  unfold v at h
  linarith

theorem step_cont (k : ℕ) (hc : 0 ≤ c) (q : ℝ) :
    Continuous (fun r => stepCost k c r q) := by
  let v := c*q^k
  have hs : Continuous (fun r => site c (reference r v)) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have ht := (((continuous_subtype_val (p:=fun x : ℝ => x ∈ Coeff)).continuousAt (x:=r)).tendsto.sub_const r.val).abs
    simp only [sub_self,abs_zero] at ht
    have hu := (ht.const_mul c).div_const 2
    rw [mul_zero,zero_div] at hu
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => dist_nonneg) fun s => ?_
    rw [Real.dist_eq]
    refine (site_lip (CDF.reference s v) (CDF.reference r v) hc).trans
      (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hi := (CDF.reference s v).gap (CDF.reference r v).toProfile (0:ℝ) c
    rw [dist₁,← sub_zero c,← smul_eq_mul,← intervalIntegral.integral_const,sub_zero]
    refine intervalIntegral.integral_mono_on hc hi intervalIntegrable_const fun t _ => ?_
    unfold reference
    split <;> simp
  unfold v at hs
  unfold stepCost
  exact (hs.sub continuous_const).add
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).mul continuous_const))

theorem positive_off_zero {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℝ}
    (hS : IsCompact S) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x ∈ S, 0 < g x → 0 < f x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ S, ε ≤ g x → δ ≤ f x := by
  have hi := hS.inter_right (isClosed_le (continuous_const (y:=ε)) hg)
  by_cases h : (S ∩ {x | ε ≤ g x}).Nonempty
  · obtain ⟨x,hx,hm⟩ := hi.exists_isMinOn h hf.continuousOn
    exact ⟨f x,hp x hx.1 (he.trans_le hx.2),fun _ h₁ h₂ => hm ⟨h₁,h₂⟩⟩
  exact ⟨1,one_pos,fun x h₁ h₂ => False.elim (h ⟨x,h₁,h₂⟩)⟩

namespace Reference
variable (A : Reference k)

theorem mass_exact (hk : 0 < k) {r : Coeff}
    (he : stepCost k A.c r A.q = stepCost k A.c A.m A.q) : r = A.m := by
  have hm := A.two_level hk (half r A.m) ⟨A.hq.1.le,A.hq.2.le⟩
  have hl : (half r A.m).val < 1 := by
    change (r.val+A.m.val)/2 < 1
    linarith [r.property.2,A.hm.2]
  have hu := A.optimal_mass hk hl (le_antisymm
    (by linarith [midpoint k A.hc.le r A.m A.q]) hm)
  have h : (r.val+A.m.val)/2 = A.m.val := congrArg Subtype.val hu
  exact Subtype.ext (by linarith)

theorem mass_limit (hk : 0 < k) {X : Type*} {l : Filter X} {r : X → Coeff}
    (h : Tendsto (fun z => stepCost k A.c (r z) A.q) l (𝓝 (cost k A.c A.star))) :
    Tendsto (fun z => (r z).val) l (𝓝 A.m.val) := by
  let g := fun r : Coeff => |r.val-A.m.val|
  have hg : Continuous g := (continuous_subtype_val.sub continuous_const).abs
  let f := fun r => stepCost k A.c r A.q - stepCost k A.c A.m A.q
  have hf : Continuous f := (step_cont k A.hc.le A.q).sub continuous_const
  have hp (r : Coeff) (_ : r ∈ univ) (hr : 0 < g r) : 0 < f r := by
    refine sub_pos.mpr (lt_of_le_of_ne (A.two_level hk r ⟨A.hq.1.le,A.hq.2.le⟩) ?_)
    intro he
    rw [A.mass_exact hk he.symm] at hr
    simp [g] at hr
  rw [A.star_cost hk] at h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hl⟩ := positive_off_zero isCompact_univ hf hg hp hε
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with z hz
  rw [Real.dist_eq]
  by_contra! h'
  have hh := hl _ (mem_univ (r z)) h'
  unfold f at hh
  linarith

end Reference
end
end OddSpin.Heat

