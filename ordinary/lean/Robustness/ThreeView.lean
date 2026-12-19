module
public import Robustness.Signed

@[expose] public section
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open scoped MatrixOrder
noncomputable section
namespace RowLP.Common
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {ρ h : ℝ}
open RowLP.Stability

def exampleRho (n : ℕ) := √(5*log n/(2*n))
def exampleCov (n : ℕ) := equi (Fin 3) (Fin n) (exampleRho n)

theorem example_weak :
    Tendsto exampleRho atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := (hl.const_mul (5/2)).sqrt
  rw [mul_zero,sqrt_zero] at ht
  exact ht.congr (fun n => by unfold exampleRho;congr 1;ring)

theorem example_minimum : ∀ᶠ n in atTop, Minimum (exampleCov n) {0} (5 * log n) := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hl := log_pos h
  have hp : (0:ℝ) < n := by linarith
  have he : level (Fin 3) (Fin n) (exampleRho n) = 5 * log n := by
    unfold level exampleRho
    rw [sq_sqrt (by positivity)]
    norm_num
    field_simp
  rw [← he]
  exact minimum _

theorem example_sandwich (h : ℝ) (hh : 0 < h) (ht : h < 1) :
    ∀ᶠ n in atTop, 5/(2*(1+h)^2) ≤ Width.least (cut (exampleCov n)) / log n ∧
      Width.least (cut (exampleCov n)) / log n ≤ 5/(2*(1-h)^2) := by
  obtain ⟨hp,hw⟩ := assumptions (V:=Fin 3) id exampleRho example_weak
  filter_upwards [hp, hw h hh,example_minimum,eventually_gt_atTop (1:ℕ)] with n ha hs hm hn
  change (exampleCov n).PosDef at ha
  change Small (Raw.normalized (exampleCov n)) h at hs
  have hq := Raw.normalized_pos ha
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have he : Width.least (boundary (energy (Raw.normalized (exampleCov n)))) = 5*log n := by
    obtain ⟨B,hb,hs',hb',hb''⟩ := Width.has_minimum (boundary (energy (Raw.normalized (exampleCov n))))
    exact le_antisymm ((hb'' _ hm.1 hm.2.1).trans hm.2.2.1.le)
      ((hm.2.2.2 _ hb hs').trans hb'.le)
  have hi := Width.min_le (cut (exampleCov n)) (boundary (energy (Raw.normalized (exampleCov n))))
    (2*(1-h)^2) (by positivity)
    (fun B => by rw [← Raw.normalized_cut ha]; exact information_energy _ hq hs ht _)
  have hv := Width.min_right (boundary (energy (Raw.normalized (exampleCov n)))) (cut (exampleCov n))
    (2*(1+h)^2) (fun B => by
      rw [← Raw.normalized_cut ha,← energy_cut _ hq]
      exact reverse_cut hq hs hh.le _)
  rw [he] at hv hi
  constructor
  · rw [div_le_div_iff₀ (by positivity) hl]; linarith only [hv]
  · have hh' : 0 < 1-h := by linarith
    rw [div_le_div_iff₀ hl (by positivity)]; linarith only [hi]

theorem example_info :
    Tendsto (fun n => Width.least (cut (exampleCov n)) / log n) atTop (𝓝 (5/2)) := by
  have hi : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hc : ContinuousAt (fun h : ℝ => 5/(2*(1+h)^2)) 0 := by fun_prop (disch:=norm_num)
    obtain ⟨h,⟨hh,ht⟩,hu⟩ := (hi.and (hc.continuousWithinAt.eventually
      (lt_mem_nhds (a:=l) (by simpa using hl)))).exists
    exact (example_sandwich h hh ht).mono fun _ he => lt_of_lt_of_le hu he.1
  · intro l hl
    have hc : ContinuousAt (fun h : ℝ => 5/(2*(1-h)^2)) 0 := by fun_prop (disch:=norm_num)
    obtain ⟨h,⟨hh,ht⟩,hu⟩ := (hi.and (hc.continuousWithinAt.eventually
      (gt_mem_nhds (a:=l) (by simpa using hl)))).exists
    exact (example_sandwich h hh ht).mono fun _ he => lt_of_le_of_lt he.2 hu


/-- The example in the introduction, uniformly over row orders. -/
theorem example_radius (r : Fin 3) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 3 × Fin n))).real
        {x | ∃ σ : Fin 3 → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (exampleCov n) *ᵥ x.ofLp)
          let w := Statement.score (exampleCov n) Y
          let p := Statement.planted r σ
          δ ≤ |Stability.margin p w / log n - (5/2 - √5)|})
      atTop (𝓝 0) := by
  obtain ⟨hp,hw⟩ := assumptions (V:=Fin 3) id exampleRho example_weak
  have hc : ∀ᶠ n : ℕ in atTop, (4+(1:ℝ))*log n ≤ 5 * log (n:ℕ) :=
    Eventually.of_forall fun _ => by norm_num
  have hz : 0 < δ / (√5+1) := by positivity
  have he := asymptotic r exampleCov hp hw example_minimum zero_lt_one hc hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ he
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  refine ⟨σ,fun good => bad.not_gt ?_⟩
  have hu := Width.rescale (t:=5/2 - √5) hl good.2.2
  rw [mul_div_cancel_right₀ _ hl.ne',sub_self,abs_zero,add_zero] at hu
  refine lt_of_le_of_lt hu ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith
end RowLP.Common
