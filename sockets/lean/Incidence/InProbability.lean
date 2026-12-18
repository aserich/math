module
public import Profiles.Statement

@[expose] public section
open Real Finset Filter Topology MeasureTheory
noncomputable section
namespace Profiles
open Sockets Selection
namespace Observed
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]


/-- Eventual membership means that the probabilities of the complements
tend to zero. This also handles changing count spaces. -/
def likely : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n => (μ n).real {ω | (⟨n,ω⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono (fun _ h => fun hn => h (hst hn))) hs
  inter_sets := by
    intro s t hs ht
    let missed (s : Set (Σ n, Ω n)) (n) := {ω : Ω n | (⟨n,ω⟩ : Σ n, Ω n) ∉ s}
    have add : Tendsto (fun n => (μ n).real (missed s n) + (μ n).real (missed t n))
        atTop (𝓝 0) := by
      exact zero_add (0:ℝ) ▸ Filter.Tendsto.add hs ht
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => le_trans ?_ (measureReal_union_le (missed s n) (missed t n))) add
    refine measureReal_mono ?_
    intro ω h
    exact not_and_or.mp h

def ToConst (f : ∀ n, Ω n → ℝ) (a : ℝ) :=
  ∀ ε > 0, Tendsto (fun n => (μ n).real {ω | ε ≤ |f n ω - a|}) atTop (𝓝 0)

theorem likely_iff (f : ∀ n, Ω n → ℝ) (a : ℝ) :
    Tendsto (fun i : Σ n, Ω n => f i.1 i.2) (likely μ) (𝓝 a) ↔ ToConst μ f a := by
  rw [Metric.tendsto_nhds]
  have h (ε : ℝ) :
      (∀ᶠ i : Σ n, Ω n in likely μ, dist (f i.1 i.2) a < ε) ↔
      Tendsto (fun n => (μ n).real {ω | ε ≤ |f n ω - a|}) atTop (𝓝 0) := by
    change Tendsto (fun n => (μ n).real {ω | ¬dist (f n ω) a < ε}) atTop (𝓝 0) ↔ _
    simp [Real.dist_eq]
  exact forall_congr' fun ε => forall_congr' fun _ => h ε

theorem size : Tendsto (fun i : Σ n, Ω n => i.1) (likely μ) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  change Tendsto (fun n => (μ n).real {ω | ¬b ≤ n}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  simp [hn]

variable {μ}

/-- Tail formulation of uniform integrability for changing count spaces. -/
def UI (μ : ∀ n, Measure (Ω n)) (r : ∀ n, Ω n → ℝ) :=
  (∀ n, Integrable (r n) (μ n)) ∧ ∀ ε > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ n,
    (∫ ω in {ω | M < |r n ω|}, |r n ω| ∂μ n) ≤ ε

theorem bounded_ui (M : ℝ) (h : 0 ≤ M) :
    UI μ (fun _ _ => M) := by
  refine ⟨fun n => integrable_const _,fun ε he => ⟨M,h,fun n => ?_⟩⟩
  simp [abs_of_nonneg h,he.le]


omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem truncation {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f r : X → ℝ} {a c M δ : ℝ} (hf : Measurable f) (hr : Measurable r)
    (hi : Integrable r ν) (hc : 0 ≤ c) (hb : ∀ x, |f x| ≤ c * |r x|)
    (hM : 0 ≤ M) (hd : 0 < δ) :
    |(∫ x, f x ∂ν) - a| ≤ δ + ν.real {x | δ ≤ |f x - a|} * (c*M+|a|) +
      c * ∫ x in {x | M < |r x|}, |r x| ∂ν := by
  let A := {x | δ ≤ |f x - a|}
  let B := {x | M < |r x|}
  have ha : MeasurableSet A := measurableSet_le measurable_const (hf.sub_const _).norm
  have hb' : MeasurableSet B := measurableSet_lt measurable_const hr.norm
  let D := A.indicator (fun _ => c*M + |a|)
  let T := B.indicator (fun x => |r x|)
  have hp (x) : 0 ≤ T x := Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
  have hi' : Integrable f ν := (hi.abs.const_mul c).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have ih : Integrable D ν := (integrable_const _).indicator ha
  have it : Integrable T ν := hi.abs.indicator hb'
  have hu (x) : ‖f x - a‖ ≤ δ + D x + c * T x := by
    rw [Real.norm_eq_abs]
    by_cases h : x ∈ A
    · have hD : D x = c*M + |a| := Set.indicator_of_mem h _
      have hv : |r x| ≤ M + T x := by
        by_cases g : x ∈ B
        · exact le_add_of_nonneg_of_le hM (Set.indicator_of_mem g (fun y => |r y|)).ge
        exact (not_lt.mp g).trans (le_add_of_nonneg_right (hp _))
      linarith [abs_sub (f x) a,hb x,mul_le_mul_of_nonneg_left hv hc]
    have hn : |f x - a| < δ := lt_of_not_ge h
    have hd' : D x = 0 := Set.indicator_of_notMem h _
    linarith [mul_nonneg hc (hp x)]
  have hdif : (∫ x, f x ∂ν) - a = ∫ x, f x - a ∂ν := by
    rw [integral_sub hi' (integrable_const a)]
    simp
  rw [← Real.norm_eq_abs,hdif]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hi'.sub (integrable_const _)).norm) (((integrable_const _).add ih).add
      (it.const_mul _)) hu).trans_eq ?_)
  rw [integral_add' ((integrable_const δ).add ih) (it.const_mul c),
    integral_add' (integrable_const δ) ih,integral_const_mul]
  simp only [D,T,integral_indicator_const _ ha,integral_indicator hb',smul_eq_mul]
  simp [A,B]

theorem expected {a c : ℝ} {f r : ∀ n, Ω n → ℝ} (hf : ∀ n, Measurable (f n))
    (hr : ∀ n, Measurable (r n)) (hi : UI μ r) (hc : 0 < c)
    (hb : ∀ n x, |f n x| ≤ c * |r n x|) (h : ToConst μ f a) :
    Tendsto (fun n => ∫ x, f n x ∂μ n) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,hM,h₀⟩ := hi.2 (ε / 3 / c) (by positivity)
  have hh := (h (ε/3) (by positivity)).mul_const (c*M+|a|)
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))] with n hn
  rw [Real.dist_eq]
  have h₁ := (le_div_iff₀' hc).mp (h₀ n)
  exact lt_of_le_of_lt (truncation (hf n) (hr n) (hi.1 n) hc.le (hb n) hM
    (a:=a) (δ:=ε/3) (by positivity)) (by linarith)
end Observed
end Profiles
