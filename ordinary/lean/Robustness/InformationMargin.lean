module
public import Robustness.CutRatio

@[expose] public section
open MultiView.Many MultiView.Many.Padding MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open RowLP.Stability hiding extract pad
noncomputable section
namespace RowLP.Width
variable {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]

/-- Re-express a cut-energy confidence interval in units of log n. -/
theorem rescale {x a l z t : ℝ} (hl : 0 < l)
    (hx : |x - (a/2 - √(a*l))| ≤ z * √(a*l)) :
    |x/l - t| ≤ z * √(a/l) + |a/l/2 - √(a/l) - t| := by
  have he : √(a/l) = √(a*l) / l := by
    conv_lhs => rw [show a/l = a*l/l^2 by field_simp]
    rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hl.le]
  rw [he]
  refine (abs_sub_le _ (a/l/2-√(a*l)/l) _).trans (add_le_add_left ?_ _)
  rw [show x/l-(a/l/2-√(a*l)/l)=(x-(a/2-√(a*l)))/l by ring,
      abs_div,abs_of_pos hl,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hx hl.le

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (o : ∀ n, D n → V) (C : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.compact (o n) (C n)) h)

include pop weak in
theorem energy_margin {c : ℝ} (hc : 4 < c)
    (ha : Tendsto (fun n => energyMin (o n) (C n) / log n) atTop (𝓝 c))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          δ ≤ |Stability.margin (Statement.planted r σ) w / log n - (c/2 - √c)|})
      atTop (𝓝 0) := by
  let a := fun n => energyMin (o n) (C n)
  choose B hm using fun n => has_minimum (boundary (weightSq (o n) (C n)))
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < log n :=
    (eventually_gt_atTop (1:ℕ)).mono fun _ h => log_pos (by exact_mod_cast h)
  let ε := (c-4)/2
  have sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n := by
    filter_upwards [hpos,ha.eventually_const_lt (show 4+ε < c by unfold ε;linarith)] with n hl hu
    exact ((lt_div_iff₀ hl).mp hu).le
  let z := δ / (√c + 1)
  have hz : 0 < z := by unfold z; positivity
  have he : z * √c + |c/2 - √c - (c/2 - √c)| < δ := by
    rw [sub_self,abs_zero,add_zero]
    have h : z * (√c+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have ht := ((ha.sqrt.const_mul z).add
    ((((ha.div_const 2).sub ha.sqrt).sub_const (c/2 - √c)).abs)).eventually_lt_const he
  have hs := sharp_margin r o C pop weak (a:=a) (B:=B)
    (Eventually.of_forall hm) (show 0 < ε by unfold ε;linarith) sep hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hs
  filter_upwards [hpos,ht] with n hl h
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  exact ⟨σ,fun good => bad.not_gt (lt_of_le_of_lt (rescale hl good.2.2.2) h)⟩

include pop weak in
/-- Section 6.2: simultaneous over all row orders, with arbitrary
view dimensions. The lower information/energy comparison is used
before minimizing, so an information-minimizer need not minimize energy. -/
theorem information_margin {c : ℝ} (hc : 2 < c)
    (hi : Tendsto (fun n => infoMin (o n) (C n) / log n) atTop (𝓝 c))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          δ ≤ |Stability.margin (Statement.planted r σ) w / log n - (c - √(2*c))|})
      atTop (𝓝 0) := by
  simpa only [show 2*c/2 = c by ring] using
    energy_margin r o C pop weak (by linarith : 4 < 2*c) (min_ratio o C pop weak hi) hδ
end RowLP.Width
