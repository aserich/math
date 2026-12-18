module
public import Selection.TrialSegment

/-! Convex support and the second variation of the interaction. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection
variable {Q : Type} [Fintype Q] {k : ℕ} {μ ν ρ : Trial Q} {p : Dist Q}
  {W : Config Q k → ℝ} {s : ℝ} {Z : Type} [TopologicalSpace Z]

def energySlope (W : Config Q k → ℝ) (μ ν : Trial Q) :=
  cross W μ ν - (k:ℝ) * energy W μ

theorem energySlope_eq (W : Config Q k → ℝ) (μ ν : Trial Q) :
    firstVariation μ ν (interaction W) = energySlope W μ ν := by
  rw [energySlope,← cross_self, cross,cross,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hc (ξ : Trial Q) : Continuous (fun u => probe ξ (slice W u i)) :=
    (probe_ct ξ).comp (slice_u W i)
  rw [← ((av_mean μ).iid k).sub (hc ν) (hc μ)]
  exact congrArg (batch (av μ) k) (funext fun u => slot_diff W μ ν i u)

theorem energy_secant (p : Dist Q) (W : Config Q k → ℝ) (μ ν : Trial Q) :
    ∃ D : ℝ → ℝ, Continuous D ∧ (∀ s,
      energy W (chord p μ ν s) - energy W μ = clip01 s * D s) ∧
        D 0 = energySlope W μ ν := by
  obtain ⟨D,hD,he,h0⟩ := batch_secant p μ ν continuous_id'
    (g:=fun _ : ℝ => interaction W) ((interaction_ct W).comp continuous_snd)
  exact ⟨D,hD,he,(h0 0 clip01_zero).trans (energySlope_eq W μ ν)⟩

/-- Convexity on the affine slice of probability laws of prescribed mean. -/
def ConvexInteraction (p : Dist Q) (W : Config Q k → ℝ) : Prop :=
  ∀ μ ν : Trial Q, Bary p μ → Bary p ν → ∀ s ∈ Set.Icc (0:ℝ) 1,
    energy W (chord p μ ν s) ≤ (1-s) * energy W μ + s * energy W ν

theorem ConvexInteraction.support (h : ConvexInteraction p W) (hm : Bary p μ)
    (hn : Bary p ν) :
    cross W μ ν - energy W ν ≤ ((k:ℝ)-1) * energy W μ := by
  obtain ⟨D,hD,he,h0⟩ := energy_secant p W μ ν
  have hd : D 0 ≤ energy W ν - energy W μ := by
    refine at_zero_le hD ?_
    filter_upwards [near01] with s hs
    have hh : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
    refine le_of_mul_le_mul_left ?_ hs.1
    have heq := he s
    rw [clip01_eq hh] at heq
    rw [← heq]
    linarith [h μ ν hm hn s hh]
  rw [h0,energySlope] at hd
  linarith

def slotsTest (W : Config Q k → ℝ) (ρ : Trial Q) (u : Fin k → Dist Q) :=
  ∑ j, probe ρ (slice W u j)

theorem slots_average (W : Config Q k → ℝ) (μ ρ : Trial Q) :
    batch (av μ) k (slotsTest W ρ) = cross W μ ρ :=
  ((av_mean μ).iid k).sum univ (f:=fun i u => probe ρ (slice W u i))
    (fun i _ => (probe_ct ρ).comp (slice_u W i))

theorem probe_joint : Continuous (Function.uncurry (probe (S:=Q))) := by
  let f : Trial Q × (Q → ℝ) → Dist Q → ℝ := fun z => ridge z.2
  have hc : Continuous (Function.uncurry f) :=
    ridge_ct.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact av_vary (ν := Prod.fst) continuous_fst hc

theorem slotsTest_ct {m : Z → Trial Q} (hm : Continuous m) (W : Config Q k → ℝ) :
    Continuous (Function.uncurry fun z => slotsTest W (m z)) := by
  unfold Function.uncurry slotsTest
  refine continuous_finsetSum _ fun i _ => ?_
  exact probe_joint.comp ((hm.comp continuous_fst).prodMk ((slice_u W i).comp continuous_snd))

/-- The polar form H''(μ)[ν−μ,ρ]. -/
def slotSlope (W : Config Q k → ℝ) (μ ν ρ : Trial Q) :=
  firstVariation μ ν (slotsTest W ρ)

theorem cross_secant (p : Dist Q) (W : Config Q k → ℝ) (μ ν : Trial Q)
    {r : Z → ℝ} {m : Z → Trial Q} (hr : Continuous r) (hm : Continuous m) :
    ∃ D : Z → ℝ, Continuous D ∧ (∀ z,
      cross W (chord p μ ν (r z)) (m z) - cross W μ (m z) = clip01 (r z) * D z) ∧
      (∀ z, clip01 (r z) = 0 → D z = slotSlope W μ ν (m z)) := by
  simpa only [slots_average,slotSlope] using batch_secant p μ ν hr (slotsTest_ct hm W)

theorem cross_chord (p : Dist Q) (W : Config Q k → ℝ) (μ ν ρ : Trial Q) (s : ℝ) :
    cross W ρ (chord p μ ν s) = (1-clip01 s)*cross W ρ μ + clip01 s*cross W ρ ν := by
  unfold cross
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hc (ξ : Trial Q) : Continuous (fun u => probe ξ (slice W u i)) :=
    (probe_ct ξ).comp (slice_u W i)
  let A := (av_mean ρ).iid k
  rw [← A.left _ (hc μ),← A.left _ (hc ν),
    ← A.add (f := fun u => (1-clip01 s)*probe μ (slice W u i))
      (g := fun u => clip01 s*probe ν (slice W u i))
      (continuous_const.mul (hc μ)) (continuous_const.mul (hc ν))]
  exact congrArg (batch (av ρ) k) (funext fun u => chord_eval _ _ _ _ (ridge_p _))

theorem slotSlope_base (p : Dist Q) (W : Config Q k → ℝ) (μ ν : Trial Q) :
    slotSlope W μ ν μ = ((k:ℝ)-1)*energySlope W μ ν := by
  obtain ⟨E,hE,he,h0⟩ := energy_secant p W μ ν
  obtain ⟨D,hD,hd,hd0⟩ := cross_secant p W μ ν continuous_id' (chord_ct p μ ν)
  have heq : ∀ᶠ s in 𝓝[>] (0:ℝ), D s = k*E s - energySlope W μ ν := by
    filter_upwards [near01] with s hs
    have hh := hd s
    rw [cross_self,cross_chord,cross_self] at hh
    apply mul_left_cancel₀ (show clip01 s ≠ 0 from (clip01_eq ⟨hs.1.le,hs.2⟩).trans_ne hs.1.ne')
    unfold energySlope
    linarith only [hh,congrArg (fun x => (k:ℝ)*x) (he s)]
  have heq0 : D 0 = k*E 0 - energySlope W μ ν := tendsto_nhds_unique_of_eventuallyEq
    hD.continuousWithinAt.tendsto
    ((hE.continuousWithinAt.tendsto.const_mul (k:ℝ)).sub_const _) heq
  rw [hd0 0 clip01_zero,chord_zero p μ ν clip01_zero,h0] at heq0
  linarith

def secondVariation (W : Config Q k → ℝ) (μ ν : Trial Q) :=
  slotSlope W μ ν ν - slotSlope W μ ν μ

