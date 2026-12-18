module
public import OnePool.StrictNoise

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}


variable {d : ℕ}

def err (I : Finset (Fin d)) (p : Fin d → Bias) := √(1 - prediction I p ^ 2)
theorem err_ct (I : Finset (Fin d)) : Continuous (err I) :=
  (continuous_const.sub ((prediction_ct I).pow 2)).sqrt

theorem sq_le_one' {z : ℝ} (h : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

theorem err_le (I : Finset (Fin d)) (p : Fin d → Bias) :
    err I p ≤ ∑ i ∈ I, affinity (p i) := by
  induction I using Finset.induction_on with
  | empty => simp [err,prediction]
  | @insert i I hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have ht : 0 ≤ 1 - prediction I p ^ 2 :=
      sub_nonneg.mpr (sq_le_one' (prediction_bound I p))
    have hu : 0 ≤ 1 - mag (p i) ^ 2 :=
      sub_nonneg.mpr (sq_le_one' (mag_bound _))
    have he : prediction (insert i I) p = mag (p i) * prediction I p := prod_insert hi
    rw [err,he,mul_pow,affinity,err]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt hu,Real.sq_sqrt ht]
    nlinarith [mul_nonneg hu ht,
      mul_nonneg (Real.sqrt_nonneg (1 - mag (p i) ^ 2)) (Real.sqrt_nonneg (1 - prediction I p ^ 2))]

theorem le_err (I : Finset (Fin d)) (p : Fin d → Bias) (i : Fin d) (hi : i ∈ I) :
    affinity (p i) ≤ err I p := by
  have he : prediction I p = mag (p i) * prediction (I.erase i) p :=
    (mul_prod_erase _ (fun j => mag (p j)) hi).symm
  apply Real.sqrt_le_sqrt
  rw [he,mul_pow]
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _)
    (sq_le_one' (prediction_bound _ _))) _

theorem marginal_bh (x : Belief) (i : Fin d) :
    inputs (common d x) (fun p => affinity (p i)) = bh x := by
  rw [inputs,← tensor_resample (g:=fun p => affinity (p i)) (fun l => av_mean (common d x l)) (af_ct.comp (continuous_apply i)) i]
  simp only [Function.update_self]
  exact (inputs_mean _).const _

theorem send_bh (x : Belief) (j : ℕ) :
    bh (out fair (send j x)) =
    inputs (common (j+1) x) (err (univ.erase 0)) := by
  rw [bh_eval (send_chan _ _),show affinity fair = 1 by simp [affinity],one_mul,send,
    message_soft (mem_univ _)]
  refine congrArg (inputs _) (funext fun p => ?_)
  dsimp only [OnePool.soft]
  refine (fair.eq (g:=fun _ => err _ p) fun u => ?_).trans (fair.const _)
  apply congrArg Real.sqrt
  cases u <;> simp [bit] <;> ring

theorem send_le (x : Belief) (j : ℕ) :
    bh (out fair (send j x)) ≤ j * bh x := by
  rw [send_bh]
  let I := (univ : Finset (Fin (j+1))).erase 0
  have he (i : Fin (j+1)) : Continuous (fun p : Fin (j+1) → Bias => affinity (p i)) :=
    af_ct.comp (continuous_apply i)
  refine ((inputs_mean _).mono (err_ct I) (continuous_finsetSum _ (fun i _ => he i))
    (err_le I)).trans_eq ?_
  rw [(inputs_mean _).sum I (fun i _ => he i)]
  simp [marginal_bh,I,card_erase_of_mem]

theorem le_send (x : Belief) {j : ℕ} (hj : 0 < j) : bh x ≤ bh (out fair (send j x)) := by
  let i : Fin (j+1) := ⟨1,by omega⟩
  rw [send_bh,← marginal_bh x i]
  exact (inputs_mean _).mono (af_ct.comp (continuous_apply i)) (err_ct _)
    fun p => le_err _ p i (mem_erase.mpr ⟨by simp [i,Fin.ext_iff],mem_univ _⟩)

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

theorem copies_bh (hL : Chan L a) (n : ℕ) :
    bh (out fair (copies L n)) = bh (out fair L) ^ n := by
  induction n with
  | zero =>
    rw [copies_zero,bh_eval (skip_chan le_rfl)]
    simp [affinity,skipObs,point]
  | succ n ih =>
    have hv : Chan (copies L n) (a^n) := stack_chan hL.ge (fun _ => hL)
    rw [copies_next,bh_both hL hv,ih,pow_succ']

theorem feed_average (x : Belief) :
    bh (out fair (P.feed x)) = P.ρ.E (fun r => bh (out fair (send (P.j r) x))) := by
  rw [bh,(P.feed_chan _).out_test _ af_ct]
  exact P.ρ.eq fun _ => ((send_chan _ _).out_test _ af_ct).symm

theorem feed_max (x : Belief) :
    bh (out fair (P.feed x)) ≤ rho P * bh x := by
  rw [feed_average,rho,← Selection.Dist.right]
  exact P.ρ.mono fun _ => send_le _ _

theorem feed_min (hj : ∀ i, 0 < P.j i) (x : Belief) :
    bh x ≤ bh (out fair (P.feed x)) := by
  rw [feed_average]
  exact (P.ρ.const _).symm.trans_le (P.ρ.mono fun r => le_send x (hj r))

theorem step_bh (hL : Chan L a) (x : Belief) :
    bh (P.B (fun _ => L) x) =
    P.edge.E (fun i => bh (out fair L) * bh (out fair (P.feed x)) ^ (P.v i - 1)) := by
  rw [Scheme.B,bh,lawSum_av _ _ _ af_ct]
  exact P.edge.eq fun i => (bh_both hL (P.repeats x (P.v i-1))).trans
    (congrArg (bh (out fair L) * ·) (copies_bh (P.feed_chan x) _))

/-- The linearization is an upper bound up to a uniform quadratic
remainder, without differentiating at a singular law. -/
theorem contraction (hL : Chan L a) (hv : ∀ i, 2 ≤ P.v i) (x : Belief) :
    bh (P.B (fun _ => L) x) ≤ (kappa P * bh (out fair L) + rho P ^ 2 * bh x) * bh x := by
  let c := bh (out fair L)
  let r := rho P * bh x
  have hr : 0 ≤ r := mul_nonneg (rho_nn P) (bh_range x).1
  let z := bh (out fair (P.feed x))
  have hz : z ∈ Set.Icc (0:ℝ) 1 := bh_range _
  rw [step_bh P hL]
  refine le_trans (P.edge.mono (g:=fun i => (if P.v i = 2 then 1 else 0)* (c*r) + r^2)
    fun i => ?_) ?_
  · by_cases hi : P.v i = 2
    · simp only [hi,ite_true,one_mul,show 2-1=1 by rfl,pow_one]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (feed_max P x) (bh_range _).1) (sq_nonneg _)
    · rw [ite_eq_right hi,zero_mul,zero_add]
      exact (mul_le_of_le_one_left (pow_nonneg hz.1 _) (bh_range _).2).trans
        ((pow_le_pow_of_le_one hz.1 hz.2 (by have := hv i; omega)).trans
        (pow_le_pow_left₀ hz.1 (feed_max P x) _))
  rw [Selection.Dist.add,Selection.Dist.const,Selection.Dist.right,kappa,two]
  dsimp [c,r]
  exact le_of_eq (by ring)
end Stability
end Codes.Density
