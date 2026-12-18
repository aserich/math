module
public import Dilute.Interval
public import Dilute.Strict
public import Dilute.Null

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
theorem sharp_number :
    155/10^11 < Statement.J prior (W (1/2)) (63/32) (trial (r:=1/1000) (by constructor <;> norm_num)) := by
  refine lt_of_lt_of_le ?_ (certificate _ (by constructor <;> norm_num)
    (by norm_num) (by norm_num))
  have h₁ := phi_hi (x:=1/2) (by norm_num)
  have h₂ := phi_lo (x:=(1/2)^2*(1-2*(2*(63/32)*(1/1000)))) (by norm_num)
  norm_num [margin,penalty] at h₁ h₂ ⊢
  linarith
theorem sharp_witness :
    Tendsto (Statement.graph prior (W (1/2)) (63/32)) atTop (𝓝 0) ∧
    ∃ μ : Statement.Law Bool, (∀ c, Statement.mean μ (fun x => x c) = (1:ℝ)/2) ∧
      (∀ f : ℝ → ℝ, Continuous f → Statement.mean μ (fun x => f (x true - x false)) =
        1/1000 * f 1 + 999/1000 * f (-1/999)) ∧
      155/10^11 < Statement.J prior (W (1/2)) (63/32) μ := by
  have hr : 1/1000 ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  refine ⟨limit_zero (by norm_num) (by norm_num) (by norm_num),trial hr,
    fun c => (admissible hr c).trans (fair c),?_,sharp_number⟩
  intro f hf
  change av (trial hr) (f ∘ mag) = _
  rw [trial_eval hr (hf.comp mag_ct)]
  norm_num [Function.comp,mag_atom,mag_common,ratio]

end Selection.Dilute
