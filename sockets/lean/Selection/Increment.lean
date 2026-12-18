module
public import Selection.Tower
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

/-- The nonempty-word contribution divided by the exposure length. -/
def arrivals (L : Rate S) (F : (S → ℝ) → ℝ) (s : ℝ) (u : S → ℝ) :=
  ∑' n : ℕ, s ^ n * series L F u (n+1)

omit [Fintype S] in
theorem arrivals_zero (L : Rate S) (F : (S → ℝ) → ℝ) (u : S → ℝ) :
    arrivals L F 0 u = L fun v => F (u*v) := by
  rw [arrivals,tsum_eq_single 0]
  · simp [series]
  intro n hn
  simp [zero_pow hn]

theorem Valid.arrivals_ct (r : Valid L b) {F : (S → ℝ) → ℝ} (hf : Growth F) :
    Continuous fun z : ℝ × (S → ℝ) => arrivals L F z.1 z.2 := by
  obtain ⟨C,hC,h⟩ := hf.quad
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let U := vol z.2 + 1
  let M := |z.1| + 1
  let T := {y : ℝ × (S → ℝ) | vol y.2 ≤ U} ∩ {y | |y.1| ≤ M}
  have hU : 1 ≤ U := le_add_of_nonneg_left (vol_nn _)
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have ht : T ∈ 𝓝 z := by
    apply inter_mem
    · exact (vol_ct.comp continuous_snd).continuousAt.eventually
        (ge_mem_nhds (show vol z.2 < U by unfold U; linarith))
    · exact continuous_fst.abs.continuousAt.eventually
        (ge_mem_nhds (show |z.1| < M by unfold M; linarith))
  have hm := r.mass_nn
  have hs := (summable_nat_add_iff 1).mpr
    ((exp_series (M * (b^2 * mass L))).summable.mul_left (C * U^2))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f := fun (n : ℕ) (y : ℝ × (S → ℝ)) => y.1 ^ n * series L F y.2 (n+1)) (fun n =>
      ((continuous_fst.pow n).mul ((r.series_ct _ hf.ct).comp continuous_snd)).continuousOn)
    hs ?_) ht
  intro n y hy
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  have hm' : |y.1| ^ n ≤ M ^ (n+1) :=
    (pow_le_pow_left₀ (abs_nonneg _) hy.2 n).trans (pow_le_pow_right₀ hM (by omega))
  refine (mul_le_mul hm' (r.series_bound (n+1) hf.ct h hU hy.1)
    (abs_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)).trans_eq ?_
  rw [mul_pow M]
  ring_nf

theorem Valid.evolve_scale (r : Valid L b) {F : (S → ℝ) → ℝ}
    (hf : Growth F) (ha : 0 ≤ a) (u : S → ℝ) :
    evolve (a • L) F u = F u + a * arrivals L F a u := by
  rw [evolve, ((r.scale ha).series_sm hf u).tsum_eq_zero_add,arrivals,← tsum_mul_left]
  congr 1
  · simp [series]
  exact tsum_congr fun n => by
    simp only [series,r.steps_scale _ hf.ct, pow_succ',mul_assoc,mul_div_assoc]

theorem dslope_ct {F : ℝ → ℝ} (hc : Continuous F) (h : DifferentiableAt ℝ F a) :
    Continuous (dslope F a) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_ne x a with rfl|hne
  · exact continuousAt_dslope_same.mpr h
  exact (continuousAt_dslope_of_ne hne).mpr hc.continuousAt

def noJump (L : Rate S) (s : ℝ) (p : Dist S) :=
  (p.E fun i => (L fun v => 1-v i) * dslope exp 0 (s * L (fun v => 1-v i))) *
  dslope (fun x => x * log x) 1 (total ((p : S → ℝ) * drift (s • L)))

theorem noJump_factor (L : Rate S) (s : ℝ) (p : Dist S) :
    score ((p : S → ℝ) * drift (s • L)) = s * noJump L s p := by
  let u := (p : S → ℝ) * drift (s • L)
  have h : s * (p.E fun i =>
      (L fun v => 1-v i) * dslope exp 0 (s * L (fun v => 1-v i))) = total u - 1 := by
    rw [← Dist.left]
    conv_rhs => rw [← p.const 1]
    change _ = p.E (drift (s • L)) - p.E _
    rw [← Dist.sub]
    refine p.eq fun i => ?_
    simpa only [sub_zero,smul_eq_mul,exp_zero,drift,Pi.smul_apply,mul_assoc] using
      sub_smul_dslope exp 0 (s * L (fun v => 1-v i))
  rw [noJump,← mul_assoc,h]
  simpa only [smul_eq_mul,log_one,mul_zero,sub_zero,score] using
    (sub_smul_dslope (fun x => x * log x) 1 (total u)).symm

theorem noJump_ct (L : Rate S) :
    Continuous fun z : ℝ × Dist S => noJump L z.1 z.2 := by
  have hd : Continuous fun z : ℝ × Dist S => drift (z.1 • L) :=
    continuous_pi fun i => (continuous_fst.mul continuous_const).rexp
  have he := dslope_ct continuous_exp (hasDerivAt_exp 0).differentiableAt
  have hl := dslope_ct continuous_mul_log (hasDerivAt_mul_log one_ne_zero).differentiableAt
  exact (Dist.continuous_E continuous_snd (fun i => continuous_const.mul
    (he.comp (continuous_fst.mul continuous_const)))).mul
    (hl.comp (total_ct.comp ((continuous_subtype_val.comp continuous_snd).mul hd)))

end
end Selection

