module

public import OddSpin.HjCounterexample

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {K : ℕ} [NeZero K] {N : ℕ} {b : ℝ} {f : ℝ → PointK K → ℝ}

def siteSum (b : ℝ) (w : Disorder N) : ℝ :=
  ∑ e : Fin N → Fin 6, (∏ i, prior b (e i)) *
    exp (noiseAt b (write e) w - N*covarianceAt b (write e) (write e))

def literalFreeEnergy (N : ℕ) (b : ℝ) :=
  -(∫ w, log (siteSum b w) ∂disorder N)/(N:ℝ)

theorem siteSum_eq (hb : Small b) (hN : 0 < N) (w : Disorder N) :
    siteSum b w = exp (-(N*priorLog b)) * ∑ s : Spins N, mass b s w := by
  rw [siteSum,← (sixEquiv N).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : write (read s) = s := read_injective (read_write (read s))
  simp only [show sixEquiv N s = read s from rfl,he,prior_identity hb hN,mass,←exp_add]
  congr 1;ring

theorem logSum_integrable (hb : Small b) (hN : 0 < N) (G : Blocks N (disorder N)) :
    Integrable (fullLog (BlockValues b G)) (disorder N) := by
  have hi (a : Pattern N) := powered_int N (nFree a) hb (x_nonneg hb a) (vOf b a)
  have he (a : Pattern N) : Integrable (fun w => exp (BlockValues b G a w*rate b))
      (disorder N) := (G.marginal a).integrable_comp (hi a)
  have ht := moment_budget hb hN
  refine (log_bound _ hb.rate_pos hb.rate_one he (le_trans ?_ ht)
    ⟨fun _ => 0, fun _ => zero_log _ _⟩).1
  exact le_of_eq (Finset.sum_congr rfl fun a _ =>
    (G.marginal a).integral_comp (hi a).aestronglyMeasurable)

theorem value_eq (hb : Small b) (hN : 0 < N) :
    literalFreeEnergy N b = freeEnergy N b := by
  let G := actual b hN
  have he (w : Disorder N) : log (siteSum b w) =
      -(N*priorLog b) + fullLog (BlockValues b G) w := by
    rw [siteSum_eq hb hN,Fintype.sum_sigma]
    simp_rw [signs_integrated hb hN]
    rw [log_mul (exp_pos _).ne' (Finset.sum_pos
      (fun a _ => exp_pos (BlockValues b G a w)) Finset.univ_nonempty).ne',log_exp]
    rfl
  rw [literalFreeEnergy,model_eq hb hN,physical]
  simp_rw [he]
  rw [integral_add (integrable_const _) (logSum_integrable hb hN G),
      integral_const,probReal_univ,one_smul]
  change -(_+_)/(N:ℝ) = priorLog b - (∫ w,fullLog (BlockValues b G) w ∂disorder N)/(N:ℝ)
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  field_simp
  ring

theorem strict_at_every_size (hb : Small b) (hN : 0 < N) (hf : GridSubsolution b f)
    (h0 : StartsAt b f) :
    f 1 (originK K) + b^2/100 ≤ literalFreeEnergy N b := by
  rw [value_eq hb hN]
  exact six_state_counterexample hb hN hf h0

theorem hj_false
    (F : (n : ℕ) → ℝ → PointK (n+1) → ℝ)
    (hf : ∀ n, GridSubsolution (1/1000000) (F n))
    (h0 : ∀ n, StartsAt (1/1000000) (F n)) :
    ¬ ∃ a : ℝ, Tendsto (fun n => F n 1 (originK (n+1))) atTop (𝓝 a) ∧
      Tendsto (fun n => literalFreeEnergy n (1/1000000)) atTop (𝓝 a) := by
  rintro ⟨a,ha,hc⟩
  exact lt_irrefl a (strict_limits (b:=1/1000000) ⟨by norm_num,le_rfl⟩ ha hc
    (fun n hn => strict_at_every_size ⟨by norm_num,le_rfl⟩ hn (hf n) (h0 n)))

end
end OddSpin.HJ

