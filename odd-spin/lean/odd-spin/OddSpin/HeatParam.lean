module

public import OddSpin.GaussIntegral

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! Differentiation and continuity under an exponentially dominated
Gaussian integral. The dominator is uniform on one common neighborhood. -/

variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {y : Y}

lemma expect_cont {v : ℝ} {G : Y → ℝ → ℝ}
    (hm : ∀ᶠ t in 𝓝 y, Continuous (G t))
    (hb : ∃ A, ∀ᶠ t in 𝓝 y, ∀ z, |G t z| ≤ maj A z)
    (hc : ∀ z, ContinuousAt (fun t => G t z) y) :
    ContinuousAt (fun t => ∫ z, G t z ∂normal v) y := by
  obtain ⟨A,ha⟩ := hb
  refine continuousAt_of_dominated (hm.mono fun _ h => h.aestronglyMeasurable)
    ?_ (maj_int v A) (Eventually.of_forall hc)
  filter_upwards [ha] with t ht
  exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (ht z)

lemma expect_deriv {v t : ℝ} {F G : ℝ → ℝ → ℝ}
    (hf : EG (F t)) (hg : Continuous (G t))
    (hb : ∃ A, ∀ᶠ r in 𝓝 t, ∀ z, |G r z| ≤ maj A z)
    (hd : ∀ᶠ r in 𝓝 t, Continuous (F r) ∧ ∀ z, HasDerivAt (fun s => F s z) (G r z) r) :
    HasDerivAt (fun s => ∫ z, F s z ∂normal v) (∫ z, G t z ∂normal v) t := by
  obtain ⟨A,ha⟩ := hb
  obtain ⟨s,hs,hso⟩ := eventually_iff_exists_mem.mp (ha.and hd)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hs
    (hd.mono fun _ h => h.1.aestronglyMeasurable) (hf.int v) hg.aestronglyMeasurable
    (Eventually.of_forall fun z r hr => (Real.norm_eq_abs _).trans_le ((hso r hr).1 z))
    (maj_int v A) (Eventually.of_forall fun z r hr => (hso r hr).2.2 z)).2

omit [FirstCountableTopology Y] in
lemma local_bound {f : Y → ℝ} (hf : ContinuousAt f y) :
    ∃ A, 0 ≤ A ∧ ∀ᶠ t in 𝓝 y, |f t| ≤ A :=
  ⟨|f y|+1,by positivity,hf.abs.tendsto.eventually (eventually_le_nhds (by linarith))⟩

omit [FirstCountableTopology Y] in
lemma choose_bound {b c : Y → ℝ} (hb : ContinuousAt b y) (hc : ContinuousAt c y) :
    ∃ A, 0 ≤ A ∧ ∀ᶠ u in 𝓝 y, |b u| ≤ A ∧ |c u| ≤ A := by
  obtain ⟨B,hB,hb'⟩ := local_bound hb
  obtain ⟨C,_,hc'⟩ := local_bound hc
  exact ⟨max B C,le_max_of_le_left hB,(hb'.and hc').mono fun _ h =>
    ⟨h.1.trans (le_max_left _ _),h.2.trans (le_max_right _ _)⟩⟩

variable {f : ℝ → ℝ}

omit [FirstCountableTopology Y] in
lemma EG.uniform_affine (hf : EG f) {b c : Y → ℝ}
    (hb : ContinuousAt b y) (hc : ContinuousAt c y) :
    ∃ A, ∀ᶠ u in 𝓝 y, ∀ z, |f (b u+c u*z)| ≤ maj A z := by
  obtain ⟨M,_,hM⟩ := choose_bound hb hc
  obtain ⟨A,hA,ha⟩ := hf.growth
  exact ⟨A*(1+M),hM.mono fun _ h z => (ha _).trans (maj_affine hA h.1 h.2 z)⟩

lemma H_cont_at (hf : EG f) {v x : Y → ℝ} (hv : ContinuousAt v y) (hx : ContinuousAt x y) :
    ContinuousAt (fun t => H (v t) f (x t)) y := by
  refine expect_cont (G := fun t z => f (x t + √(v t)*z))
    (Eventually.of_forall fun t => (hf.affine _ _).cont)
    (hf.uniform_affine hx hv.sqrt) ?_
  intro z
  exact hf.cont.continuousAt.comp (hx.add (hv.sqrt.mul continuousAt_const))

lemma H_cont (hf : EG f) (v : ℝ) : Continuous (H v f) :=
  continuous_iff_continuousAt.mpr fun _ => H_cont_at hf continuousAt_const continuousAt_id

lemma maj_shift {A : ℝ} (hA : 0 ≤ A) (v x z : ℝ) :
    maj A (x+√v*z) ≤ maj A x * maj (A*√v) z := by
  unfold maj
  rw [← exp_add,exp_le_exp]
  have h := abs_add_le x (√v*z)
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at h
  linarith [mul_le_mul_of_nonneg_left h hA, mul_nonneg hA (sqrt_nonneg v)]

lemma EG.heat (hf : EG f) (v : ℝ) : EG (H v f) := by
  obtain ⟨A,hA,ha⟩ := hf.growth
  let B := ∫ z, maj (A*√v) z ∂normal 1
  have hb : 0 ≤ B := integral_nonneg fun _ => (maj_pos _ _).le
  refine ⟨H_cont hf v,A+B,by positivity,fun x => ?_⟩
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono ((hf.affine x (√v)).int 1).abs
    ((maj_int 1 (A*√v)).const_mul (maj A x)) (fun z => (ha _).trans (maj_shift hA v x z))
  rw [integral_const_mul] at h
  exact h.trans (by rw [← maj_mul]; exact mul_le_mul_of_nonneg_left (maj_dom hb) (maj_pos _ _).le)

theorem H_add_time {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hf : EG f) (x : ℝ) :
    H v (H t f) x = H (v+t) f x := semigroup hv ht hf (H_cont hf t) x

end
end OddSpin.Heat
