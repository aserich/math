module
public import Dilute.Interval
public import Dilute.Strict
public import Dilute.Null

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- The gap interval is nonempty for every positive contrast below one.
Here phi(x) = x log x - x + 1 and W a is 1+a for a match, 1-a otherwise. -/
theorem nonempty_interval {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    0 < phi (1+a) / phi (1+a^2) ∧ phi (1+a) / phi (1+a^2) < 1/a^2 := by
  exact ⟨div_pos (phi_pos ha) (phi_pos ⟨sq_pos_of_pos ha.1,
    pow_lt_one₀ ha.1.le ha.2 (by decide)⟩),strictly_below ha⟩

/-- Fair binary model, mean degree d, no extra observations.
The trial is only required to have the prescribed barycenter. -/
theorem interval {a d : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : phi (1+a) / phi (1+a^2) < d) (hu : d ≤ 1/a^2) :
    Tendsto (Statement.graph prior (W a) (d/2)) atTop (𝓝 0) ∧
    ∃ μ : Statement.Law Bool, (∀ c, Statement.mean μ (fun x => x c) = (1:ℝ)/2) ∧
      0 < Statement.J prior (W a) (d/2) μ := by
  have hd0 := lt_trans (nonempty_interval ha).1 hd
  have hp := phi_pos (x:=a^2) ⟨sq_pos_of_pos ha.1,pow_lt_one₀ ha.1.le ha.2 (by decide)⟩
  have hb := (le_div_iff₀ (sq_pos_of_pos ha.1)).mp hu
  refine ⟨limit_zero (by rw [abs_of_pos ha.1];exact ha.2.le) (by positivity)
    (by linarith),?_⟩
  obtain ⟨μ,hm,hJ⟩ := strict_trial ha hd0 ((div_lt_iff₀ hp).mp hd)
  exact ⟨μ,fun c => (hm c).trans (fair c),hJ⟩

/-- An explicit witness. Its posterior mean is 1 with probability 1/1000
and -1/999 otherwise. The bound is certified using rational arithmetic. -/
theorem witness :
    Tendsto (Statement.graph prior (W (1/2)) (63/32)) atTop (𝓝 0) ∧
    ∃ μ : Statement.Law Bool, (∀ c, Statement.mean μ (fun x => x c) = (1:ℝ)/2) ∧
      (∀ f : ℝ → ℝ, Continuous f → Statement.mean μ (fun x => f (x true - x false)) =
        1/1000 * f 1 + 999/1000 * f (-1/999)) ∧
      1/10^9 < Statement.J prior (W (1/2)) (63/32) μ := by
  have hr : 1/1000 ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  refine ⟨limit_zero (by norm_num) (by norm_num) (by norm_num),trial hr,
    fun c => (admissible hr c).trans (fair c),?_,concrete⟩
  intro f hf
  change av (trial hr) (f ∘ mag) = _
  rw [trial_eval hr (hf.comp mag_ct)]
  norm_num [Function.comp,mag_atom,mag_common,ratio]

end
end Selection.Dilute
