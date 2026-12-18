module
public import Bethe.FinitePoint

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

theorem bool_entropy (p : Dist Bool) : p.H = h (p true) := by
  have hh : p false = 1 - p true := by
    have hl := p.2.2
    rw [Fintype.sum_bool] at hl
    linarith
  rw [Dist.H,Fintype.sum_bool,h,hh]

namespace Policy
variable {I : Type} [Fintype I] (U : Policy I Bool)

theorem one_int (i : I) : Integrable (fun w => U.p w i true) (labels I) :=
  int_bound (U.meas i true) (fun w => by
    rw [abs_of_nonneg ((U.p w i).nn true)];exact (U.p w i).le true)

theorem payoff_mean (i : I) (a : ℝ) :
    (∫ w, if U.output w i then a else 0 ∂labels I) =
    ∫ w, U.p w i true * a ∂labels I := by
  have hf := U.code.integrable (labels I) (fun y => if y i then a else 0)
  rw [labels,integral_prod _ hf,integral_prod _ ((U.one_int i).mul_const a)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have hi := (U.code.comp (measurable_const (a:=t) |>.prodMk measurable_id)).integrable
    (cube I) (fun y => if y i then a else 0)
  dsimp only [id_eq] at hi ⊢
  rw [← integrate_refresh i _ hi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have he (x : ℝ) : U.output (t,Function.update u i x) i = (U.p (t,u) i).draw x := by
    simp only [output,U.unchanged t u i x i le_rfl,Function.update_self]
  simp_rw [he]
  simpa [Dist.E] using (U.p (t,u) i).integral_draw (fun y => if y then a else 0)

def adjusted (w : Sample I) (i : I) (a : ℝ) :=
  (U.p w i).H + U.p w i true * log a - log (1+a)

omit [Fintype I] in
theorem adjusted_reward (w : Sample I) (i : I) (a : ℝ) :
    U.adjusted w i a = reward a (U.p w i true) := by rw [adjusted,reward,bool_entropy]

theorem adjusted_int (i : I) (a : ℝ) :
    Integrable (fun w => U.adjusted w i a) (labels I) :=
  ((Dist.int_entropy _ (U.meas i)).add ((U.one_int i).mul_const _)).sub (integrable_const _)

end Policy

namespace Model
open Graph Labels
variable {G : Graph} (M : Model G) (D : Scope) (B : Plan)
    {r k s : ℕ} {v u : G.V} {e f : G.E} {a : G.Dart} {w z : Sample G.E}

variable (U : Policy G.E Bool) {Q : Palette} {c W L : ℝ} {d : ℕ}


def payoffSum (w : Sample G.E) :=
  (∑ e, U.adjusted w e (M.w e)) +
    ∑ v, (M.b v + M.piecewise M.c (active (U.output w)) v)

theorem payoffSum_int : Integrable (M.payoffSum U) (labels G.E) :=
  (integrable_finsetSum _ (fun e _ => U.adjusted_int e _)).add
    (U.code.integrable _ (fun y => ∑ v, (M.b v + M.piecewise M.c (active y) v)))

theorem payoff_identity :
    ∫ w, M.payoffSum U w ∂labels G.E = U.value M.bondEnergy - M.normSum := by
  let f (w : Sample G.E) (e : G.E) := (U.p w e).H +
    (if U.output w e then log (M.w e) else 0) - log (1+M.w e)
  have he (w) : U.payoff M.bondEnergy w - M.normSum =
      (∑ e, f w e) + ∑ v, (M.b v + M.piecewise M.c (active (U.output w)) v) := by
    simp only [Policy.payoff,M.objective,pins,active,sum_filter,normSum,f,
      sum_sub_distrib,sum_add_distrib]
    ring
  have ha (e) := Dist.int_entropy (labels G.E) (U.meas e)
  have hb (e : G.E) := U.code.integrable (labels G.E) (fun y => if y e then log (M.w e) else 0)
  have hf (e) : Integrable (fun w => f w e) (labels G.E) :=
    ((ha e).add (hb e)).sub (integrable_const _)
  have hg := U.code.integrable (labels G.E) (fun y =>
    ∑ v, (M.b v + M.piecewise M.c (active y) v))
  calc
    _ = ∫ w, U.payoff M.bondEnergy w - M.normSum ∂labels G.E := by
      simp_rw [he,payoffSum]
      rw [integral_add (integrable_finsetSum _ (fun e _ => U.adjusted_int e _)) hg,
        integral_add (integrable_finsetSum _ (fun e _ => hf e)) hg,
        integral_finsetSum _ (fun e _ => U.adjusted_int e _),
        integral_finsetSum _ (fun e _ => hf e)]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      unfold Policy.adjusted f
      erw [integral_sub ((ha e).add ((U.one_int e).mul_const (log (M.w e)))) (integrable_const _),
        integral_sub ((ha e).add (hb e)) (integrable_const _),
        integral_add (ha e) ((U.one_int e).mul_const (log (M.w e))),integral_add (ha e) (hb e),
        U.payoff_mean]
    _ = _ := by
      rw [integral_sub (U.payoff_int _) (integrable_const _)]
      simp [Policy.value]
theorem pay_star (w : Sample G.E) :
    (∑ v, G.star v (fun a => reward (M.w a.1) (U.p w a.1 true)) / 2) =
      ∑ e, U.adjusted w e (M.w e) := by
  rw [← sum_div,G.star_sum,Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool,U.adjusted_reward]
  dsimp only;ring

theorem local_error (hg : G.Clean k) (hk : 0 < k) (w : Sample G.E) :
    (∑ v, M.localPoint U k v w) ≤ M.payoffSum U w ∧
    M.payoffSum U w ≤ (∑ v, M.localPoint U k v w) + G.n * (log (1+M.c)/k) := by
  unfold localPoint payoffSum
  rw [sum_add_distrib,pay_star,add_comm]
  have hh (v : G.V) := M.grove_error (hg v) (active (U.output w)) M.hc hk
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun v _ => add_le_add le_rfl (hh v).1)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [show G.n*(log (1+M.c)/k) = ∑ _v : G.V, log (1+M.c)/k by simp [Graph.n],
    ← sum_add_distrib]
  exact sum_le_sum fun v _ => by rw [add_assoc];exact add_le_add le_rfl (hh v).2

def normalized := (U.value M.bondEnergy - M.normSum) / G.n

theorem avg_sum (ht : M.unroll.Box Q d W L) (hg : G.Clean (B.r+k+1)) :
    B.score M.unroll M.c k =
      (∫ w, ∑ v, M.localPoint (M.byView B) k v w ∂labels G.E) / G.n := by
  have hi (v : G.V) : Integrable (M.localPoint (M.byView B) k v) (labels G.E) :=
    int_bound (M.local_meas _ _ _) fun w => by
      rw [← M.point_read B];exact B.point_bound _ ht M.hc k v
  erw [Plan.score,M.unroll_integral,integral_finsetSum _ (fun v _ => hi v)]
  exact congrArg (· / G.n) (sum_congr rfl fun v _ => M.avg_finite B ht.exact hg v)

theorem read_bounds (ht : M.unroll.Box Q d W L) (hg : G.Clean (B.r+k+1)) (hk : 0 < k) :
    B.score M.unroll M.c k ≤ M.normalized (M.byView B) ∧
    M.normalized (M.byView B) ≤ B.score M.unroll M.c k + log (1+M.c)/k := by
  have hi (v : G.V) : Integrable (M.localPoint (M.byView B) k v) (labels G.E) :=
    int_bound (M.local_meas _ _ _) fun w => by
      rw [← M.point_read B];exact B.point_bound _ ht M.hc k v
  have h := integrable_finsetSum univ (fun v _ => hi v)
  have he := M.local_error (M.byView B) (hg.mono (show k ≤ B.r+k+1 by omega)) hk
  rw [M.avg_sum B ht hg,normalized,← M.payoff_identity]
  refine ⟨div_le_div_of_nonneg_right
      (integral_mono h (M.payoffSum_int _) fun w => (he w).1) G.n_pos.le,?_⟩
  have hh := integral_mono (M.payoffSum_int _)
    (show Integrable (fun w => (∑ v, M.localPoint (M.byView B) k v w) + G.n*(log (1+M.c)/k))
      (labels G.E) from h.add (integrable_const _)) (fun w => (he w).2)
  rw [integral_add h (integrable_const _)] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  rw [div_le_iff₀ G.n_pos,add_mul,div_mul_cancel₀ _ G.n_pos.ne',mul_comm _ G.n]
  exact hh

theorem read_le (ht : M.unroll.Box Q d W L) (hg : G.Clean (B.r+k+1)) (hk : 0 < k) :
    B.score M.unroll M.c k ≤ M.pressure := by
  have hw (e : G.E) : 0 < M.w e := by
    have hh := (ht.log_ok (G.left e) _ ((G.num_port _ (e,true)).mpr rfl)).1
    change 0 < M.portWeight _ at hh
    rwa [M.portWeight_num] at hh
  have hh := (M.byView B).upper M.bondEnergy
  rw [M.bondEnergy_partition hw] at hh
  exact (M.read_bounds B ht hg hk).1.trans
    (div_le_div_of_nonneg_right (sub_le_sub hh le_rfl) G.n_pos.le)

end Model
end
end Bethe
