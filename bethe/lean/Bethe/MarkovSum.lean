module
public import Bethe.MarkovCovariance
public import Bethe.WalkBall

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {W p : ℝ}

variable (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ)


theorem half_path_sum (r : ℕ) (v : T.V) (i : ℕ) :
    (∑ l ∈ T.layers r v ((T.ports v).erase i), pathSlope T c u v l) =
      T.susceptibilityHalf c u r v i := by
  induction r generalizing v i with
  | zero => simp [layers,susceptibilityHalf]
  | succ r ih =>
    rw [sum_layers,susceptibilityHalf,pathSlope]
    congr 1; apply sum_congr rfl
    intro j hj
    simp only [pathSlope,← Finset.mul_sum,onward,ih,flip]

theorem path_sum (r : ℕ) (v : T.V) :
    (∑ l ∈ T.layers (r+1) v (T.ports v), pathSlope T c u v l) =
      T.susceptibilityFull c u r v := by
  rw [sum_layers,susceptibilityFull,pathSlope]
  congr 1;apply sum_congr rfl
  intro i hi
  simp only [pathSlope,← Finset.mul_sum,onward,half_path_sum,flip]

def total (x : T.V → ℝ) (v : T.V) :=
  ∑' l : T.Vertex v, ENNReal.ofReal (covariance T c u v (x v) l.val)

variable {T c u} {x : T.V → ℝ}

theorem finite_cov (hc : 0 < c) (u : T.V → ℕ → ℝ) (v : T.V) (hp : UnitProb p) (r : ℕ) :
    (∑ l ∈ T.layers (r+1) v (T.ports v), covariance T c u v p l) =
      p*(1-p)*T.susceptibilityFull c u r v := by
  simp only [cov_eq u hc _ hp,← mul_sum,path_sum]

theorem sum_cov (hc : 0 < c) (u : T.V → ℕ → ℝ) (x : T.V → ℝ) (v : T.V) (hp : UnitProb (x v)) :
    total T c u x v = T.susceptibility c x u v := by
  unfold total susceptibility
  rw [T.over_tree v (fun l => ENNReal.ofReal (covariance T c u v (x v) l))]
  apply iSup_congr
  intro r
  rw [← finite_cov hc u v hp r, ENNReal.ofReal_sum_of_nonneg (fun l _ => cov_nn u hc v hp l)]

theorem meas_slope (c : ℝ) (hu : T.Messages u) (i : ℕ) :
    Measurable fun v => T.slopeAt c u v i := by
  have hm := T.mflip hu i
  have hw := T.mw i
  unfold slopeAt dg gDen
  fun_prop

theorem meas_half (c : ℝ) (hu : T.Messages u) (r : ℕ) :
    T.Messages (T.susceptibilityHalf c u r) := by
  induction r with
  | zero => intro i; simp only [susceptibilityHalf]; exact measurable_const
  | succ r ih =>
    intro i
    simp only [susceptibilityHalf]
    exact measurable_const.add (meas_sum (meas_discrete (fun s : Finset ℕ => s.erase i) T.mp)
      fun j => (meas_slope c hu j).mul (T.mflip ih j))

theorem meas_total (hc : 0 < c) (hu : T.Messages u) (hx : T.Trial c x) :
    Measurable (total T c u x) := by
  rw [show total T c u x = T.susceptibility c x u from
    funext fun v => sum_cov hc u x v (hx.unit hc v)]
  exact Measurable.iSup fun r =>
    ((hx.meas.mul (measurable_const.sub hx.meas)).mul (measurable_const.add
      (meas_sum T.mp fun i => (meas_slope c hu i).mul (T.mflip (meas_half c hu r) i)))).ennreal_ofReal

/-- Lemma 5. All optimizing chains simultaneously, for almost every
positive shift. Includes the root variance in the nonnegative sum. -/
theorem summability (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    ∀ᵐ t : ℝ, 0 < t → ∀ x, T.On c t x →
      (∫⁻ v, total T c (T.msg c x) x v ∂T.μ) < ∞ := by
  obtain ⟨X,h⟩ := branch_exists hc hW
  filter_upwards [h.ae_deriv hc hW] with t hd ht x hx
  rw [show total T c (T.msg c x) x = T.susceptibility c x (T.msg c x) from
    funext fun v => sum_cov hc _ _ v (hx.trial.unit hc v)]
  exact (h.integral_response hc hW hf ht hx hd.hasDerivAt).trans_lt ENNReal.ofReal_lt_top

end
end Bethe.Tree.Markov
