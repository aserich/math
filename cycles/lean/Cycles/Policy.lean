module
public import Cycles.Rank
public import Cycles.ContinuousDraw
public import Cycles.Approximation

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Real Finset Labels
open scoped Classical

variable {I X Ω : Type} [Fintype X] [LinearOrder X] [OrderBot X]

omit [LinearOrder X] [OrderBot X] in
theorem Dist.H_le (p : Dist X) : p.H ≤ Fintype.card X := by
  exact (sum_le_sum (s := univ) (fun x _ =>
    (negMulLog_le_one_sub_self (p.nn x)).trans (sub_le_self _ (p.nn x)))).trans_eq (by simp)

variable [MeasurableSpace Ω]

omit [LinearOrder X] [OrderBot X] in
theorem Dist.meas_entropy {p : Ω → Dist X} (h : ∀ x, Measurable (fun u => p u x)) :
    Measurable (fun u => (p u).H) :=
  Finset.measurable_sum _ fun i _ => continuous_negMulLog.measurable.comp (h i)

omit [LinearOrder X] [OrderBot X] in
theorem Dist.int_entropy (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : Ω → Dist X} (h : ∀ x, Measurable (fun u => p u x)) :
    Integrable (fun u => (p u).H) μ :=
  Integrable.of_bound (meas_entropy h).aestronglyMeasurable (Fintype.card X)
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs,abs_of_nonneg (p u).H_nonneg]
                                      exact (p u).H_le)

omit [OrderBot X] in
theorem Dist.meas_tail {p : Ω → Dist X} (h : ∀ x, Measurable (fun u => p u x)) (a : X) :
    Measurable (fun u => (p u).tail a) :=
  Finset.measurable_sum _ fun i _ => (h i).mul measurable_const

theorem Dist.output_code {p : Ω → Dist X} (h : ∀ x, Measurable (fun u => p u x))
    {t : Ω → ℝ} (ht : Measurable t) :
    Code (fun u => (p u).draw (t u)) := by
  apply Code.order
  intro a
  simp only [draw_event]
  exact (ms_const _).union (measurableSet_le ht (meas_tail h a))

abbrev Sample (I : Type) := (I → ℝ) × (I → ℝ)
def labels (I : Type) [Fintype I] := (cube I).prod (cube I)
instance [Fintype I] : IsProbabilityMeasure (labels I) := by unfold labels; infer_instance

/-- The inputs are independent unit-interval priorities and independent unit-interval
uniforms. Values off their support are arbitrary measurable extensions. -/
structure Policy (I X : Type) [Fintype X] where
  p : Sample I → I → Dist X
  meas : ∀ i x, Measurable (fun w => p w i x)
  earlier : ∀ i t u v, (∀ j, t j < t i → u j = v j) → p (t,u) i = p (t,v) i

namespace Policy
variable (P : Policy I X)

/-- Literal locality with the actual priorities visible, including their magnitudes. -/
def Local (F : Frame I) (s : ℕ) : Prop :=
  ∀ {i j e}, F.Iso s i j e → ∀ w z : Sample I,
    (∀ a ∈ F.B s i, z.1 (e a) = w.1 a) →
    (∀ a ∈ F.B s i, w.1 a < w.1 i → z.2 (e a) = w.2 a) →
    P.p w i = P.p z j

def output (w : Sample I) (i : I) := (P.p w i).draw (w.2 i)

variable [Fintype I]

theorem code : Code P.output :=
  Code.pi (fun i => Dist.output_code (P.meas i) ((measurable_pi_apply i).comp measurable_snd))

def payoff (H : (I → X) → ℝ) (w : Sample I) :=
  (∑ i, (P.p w i).H) + H (P.output w)

def value (H : (I → X) → ℝ) := ∫ w, P.payoff H w ∂labels I

theorem payoff_int (H : (I → X) → ℝ) : Integrable (P.payoff H) (labels I) :=
  (integrable_finsetSum _ (fun i _ => Dist.int_entropy (labels I) (P.meas i))).add
    (P.code.integrable (labels I) H)

omit [LinearOrder X] [OrderBot X] in
theorem unchanged (t u : I → ℝ) [DecidableEq I] (i : I) (x : ℝ)
    (j : I) (h : Labels.rank t j ≤ Labels.rank t i) :
    P.p (t,Function.update u i x) j = P.p (t,u) j :=
  P.earlier j _ _ _ fun _ ha => Function.update_of_ne
    (fun e => ((rank_lt ha).trans_le h).ne (congrArg _ e)) _ _

variable [DecidableEq I] (H : (I → X) → ℝ)

def surprisal (t u : I → ℝ) (i : I) :=
  -log (Chain.cond H (Labels.rank t) i (P.output (t,u)) (P.output (t,u) i))

theorem surprise_int (t : I → ℝ) (i : I) :
    Integrable (fun u => P.surprisal H t u i) (cube I) :=
  (P.code.comp (measurable_const (a := t) |>.prodMk measurable_id)).integrable _
    (fun y => -log (Chain.cond H (Labels.rank t) i y (y i)))

theorem surprise_change (t u : I → ℝ) (i : I) (x : ℝ) :
    P.surprisal H t (Function.update u i x) i =
      -log (Chain.cond H (Labels.rank t) i (P.output (t,u)) ((P.p (t,u) i).draw x)) := by
  have he : Chain.cond H (Labels.rank t) i (P.output (t,Function.update u i x)) =
      Chain.cond H (Labels.rank t) i (P.output (t,u)) := by
    apply Chain.cond_past
    intro j hj
    have hji : j ≠ i := fun e => hj.ne (congrArg _ e)
    simp only [output,P.unchanged t u i x j hj.le,Function.update_of_ne hji]
  rw [surprisal,he]
  simp only [output,P.unchanged t u i x i le_rfl,Function.update_self]

theorem entropy_le_cross (t : I → ℝ) (i : I) :
    ∫ u, (P.p (t,u) i).H ∂cube I ≤ ∫ u, P.surprisal H t u i ∂cube I := by
  have hf := P.surprise_int H t i
  have hi := (refresh_preserves i).integrable_comp_of_integrable hf
  rw [← integrate_refresh i _ hf]
  apply integral_mono (Dist.int_entropy _ fun x =>
    (P.meas i x).comp (measurable_const.prodMk measurable_id)) hi.integral_prod_left
  intro u
  change (P.p (t,u) i).H ≤ ∫ x, P.surprisal H t (Function.update u i x) i ∂unitLaw
  simp_rw [surprise_change]
  exact (Dist.cross _ _ (Chain.cond_pos _ _ _ _)).trans_eq
    ((P.p (t,u) i).integral_draw (fun y => -log
      (Chain.cond H (Labels.rank t) i (P.output (t,u)) y))).symm

theorem upper_at (t : I → ℝ) :
    ∫ u, P.payoff H (t,u) ∂cube I ≤ log (partition H) := by
  have hi (i : I) : Integrable (fun u => (P.p (t,u) i).H) (cube I) :=
    Dist.int_entropy _ (fun x => (P.meas i x).comp (measurable_const.prodMk measurable_id))
  have hy : Integrable (fun u => H (P.output (t,u))) (cube I) :=
    (P.code.comp (measurable_const (a := t) |>.prodMk measurable_id)).integrable _ H
  unfold payoff
  rw [integral_add (integrable_finsetSum _ fun i _ => hi i) hy,
    integral_finsetSum _ (fun i _ => hi i)]
  refine (add_le_add (sum_le_sum (fun i _ => P.entropy_le_cross H t i)) le_rfl).trans_eq ?_
  rw [← integral_finsetSum _ (fun i _ => P.surprise_int H t i),
    ← integral_add (integrable_finsetSum _ fun i _ => P.surprise_int H t i) hy]
  refine (integral_congr_ae (Eventually.of_forall (fun u =>
    Chain.log_chain H (Labels.rank t) (P.output (t,u))))).trans ?_
  simp

theorem upper : P.value H ≤ log (partition H) := by
  have hi := P.payoff_int H
  rw [value,labels,integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const _) (P.upper_at H)).trans_eq (by simp)

end Policy
end
end Cycles
