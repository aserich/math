module
public import Sockets.PortSampling

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable [DecidableEq Y] [Fintype Q] {w : Fin k → Wire n k} {f : Config Q k → ℝ}

def answerCost (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) :=
  ((wireLaw n tag).E fun e =>
    (iid M.prior n).E (trueCost (network M (full Q k n) e))) / n

def meanCost (M : Model S Q k) :=
  M.prior.E (trueCost M.localObs) + (joint (slotPrior M)).E (trueCost M.factor)

def mutualInfo (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) :=
  ((wireLaw n tag).E fun e =>
    informationGiven (iid M.prior n) (network M (full Q k n) e)) / n

omit [Fintype Q] in
theorem Ready.identity_info (l : Ready M tag b) (n : ℕ) :
    mutualInfo M tag n = answerCost M tag n - density M tag n := by
  simp only [mutualInfo,fun e => information_identity (l.net (legal_full l.ge) e),
    Dist.sub,sub_div]
  rfl

omit [Fintype Q] in
theorem Ready.cost_formula (l : Ready M tag b) (e : Design n tag) (z : Config S n) :
    trueCost (network M (full Q k n) e) z =
    (∑ i, trueCost M.localObs (z i)) + ∑ r, trueCost M.factor (readRow M e r z) := by
  have ha (i : Fin n) : Block (observed M i) b := l.loc.map _
  have hb (i : Fin n) : Block (atRow M (full Q k n) e i) b := l.fac.map (readRow M e i)
  rw [network,trueCost_times (stack_block l.ge ha) (stack_block l.ge hb),
    trueCost_stack l.ge ha,trueCost_stack l.ge hb]
  rfl

omit [Fintype Q] in
theorem Ready.mean_formula (l : Ready M tag b) (n : ℕ) :
    answerCost M tag n =
    (n*M.prior.E (trueCost M.localObs) +
      ∑ r, (wireLaw n tag).E (fun e => (iid M.prior n).E fun z =>
        trueCost M.factor (readRow M e r z))) / n := by
  have he (i : Fin n) :
      (iid M.prior n).E (fun z => trueCost M.localObs (z i)) = M.prior.E (trueCost M.localObs) :=
    joint_one (fun _ => M.prior) i _
  simp only [answerCost,fun e => funext (l.cost_formula (n := n) e),Dist.add,Dist.sum,he,Dist.const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Ready.answer_bound [NeZero n] (l : Ready M tag b) (hc : 0 ≤ C)
    (h : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    |answerCost M tag n - meanCost M| ≤ 4*C*k*k*(n:ℝ)⁻¹ := by
  let f (r : Fin n) := (wireLaw n tag).E fun e => (iid M.prior n).E fun z =>
    trueCost M.factor (readRow M e r z)
  let A := (joint (slotPrior M)).E (trueCost M.factor)
  have he (r : Fin n) : |f r - A| ≤ 4*C*k*k*(n:ℝ)⁻¹ :=
    row_average M l.routing hc (trueCost_bound l.fac.toChan h) r
  have hx : answerCost M tag n - meanCost M = (∑ r, (f r - A)) / n := by
    rw [l.mean_formula,meanCost,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sub_eq_iff_eq_add]
    change ((n:ℝ)*_ + (∑ r, f r)) / n = _ + (_ + A)
    field_simp [(cast_pos n).ne']
    ring
  rw [hx,abs_div,abs_of_pos (cast_pos n),div_le_iff₀ (cast_pos n)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => he r)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem Ready.answer_limit (l : Ready M tag b) :
    Tendsto (answerCost M tag) atTop (𝓝 (meanCost M)) := by
  obtain ⟨C,hC,h⟩ := phi_cap b
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_positive,reciprocal_small (4*C*k*k)
    (show 0 < ε/2 by positivity)] with n _ hn
  rw [Real.dist_eq]
  exact ((l.answer_bound hC.le h).trans hn).trans_lt (by linarith)

theorem Ready.mutualInfo_limit [Nonempty Q] [Nonempty S] (l : Ready M tag b)
    (ho : Maximum M (stage Q k 1) c) :
    Tendsto (mutualInfo M tag) atTop (𝓝 (meanCost M - c)) := by
  rw [funext l.identity_info]
  exact l.answer_limit.sub (l.limit ho)

end
end Sockets

