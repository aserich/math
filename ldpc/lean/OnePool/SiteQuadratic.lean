module
public import OnePool.Perturbation

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

/-- Swapping two independent observations at any prior. -/
theorem commute (hL : Chan L a) (hK : Chan K b) (p : Bias) :
    out p (L ⋆ₛ K) = out p (K ⋆ₛ L) := by
  exact same_out (hL.both hK) (hK.both hL) (hL.flip hK) p

/-- Variable degree two edge weight, derivative of the check edge
polynomial at one, and their product. -/
def two := P.edge.E (fun a => if P.v a = 2 then 1 else 0)
def rho := P.ρ.E (fun r => (P.j r : ℝ))
def kappa := two P * rho P
def first (t : ℝ) := P.ρ.E (fun r => single (P.j r) t)

theorem rho_nn : 0 ≤ rho P :=
  sum_nonneg fun _ _ => mul_nonneg (P.ρ.nn _) (by positivity)

theorem two_nn : 0 ≤ two P :=
  sum_nonneg fun _ _ => mul_nonneg (P.edge.nn _) (by dsimp; split <;> norm_num)

theorem first_nn (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ first P t :=
  sum_nonneg fun _ _ => mul_nonneg (P.ρ.nn _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr ht.2) _))

theorem first_ct : Continuous (first P) :=
  Selection.Dist.continuous_E continuous_const fun _ =>
    continuous_const.mul ((continuous_const.sub continuous_id).pow _)

theorem first_zero : first P 0 = rho P := by simp [first,single,rho]

theorem two_count :
    P.α.E (fun a => if P.v a = 2 then 1 else 0) = P.mean * two P / 2 := by
  rw [two,P.size_biased,← Selection.Dist.div]
  apply P.α.eq
  intro i
  by_cases hv : P.v i = 2 <;> simp [hv]

theorem mixture (x y : Belief) :
    av y (fun p => remaining p (P.feed x)) =
      P.ρ.E (fun r => residual (P.j r) x y) := by
  have he (p : Bias) : remaining p (P.feed x) =
      P.ρ.E (fun r => remaining p (send (P.j r) x)) := by
    rw [remaining,(P.feed_chan x).out_test p entropy_ct]
    exact P.ρ.eq fun r => ((send_chan _ _).out_test p entropy_ct).symm
  simp_rw [he]
  exact finite_exchange (av_mean y) P.ρ (fun p r => remaining p (send (P.j r) x))
    fun r => (av_ct entropy_ct).comp (send_chan _ _).out_ct

theorem one_feed (hL : Chan L a) (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * first P t * remaining fair (L ⋆ₛ send 1 x) ≤
      remaining fair (L ⋆ₛ P.feed (perturb x t)) := by
  unfold remaining
  rw [hL.tower (send_chan _ _) _ entropy_ct,hL.tower (P.feed_chan _) _ entropy_ct]
  change t*first P t*pairCost x (out fair L) ≤
    av (out fair L) fun p => remaining p (P.feed (perturb x t))
  rw [mixture,first,← Selection.Dist.left,← Selection.Dist.right]
  exact P.ρ.mono fun _ => single_bound _ _ _ ht

theorem two_feeds (hL : Chan L a) (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (t * first P t)^2 * pairCost x (evolve L x) ≤
      remaining fair (L ⋆ₛ copies (P.feed (perturb x t)) 2) := by
  let F := P.feed (perturb x t)
  let W := send 1 x
  have hf : Chan F 2 := P.feed_chan _
  have hw : Chan W 2 := send_chan _ _
  rw [copies_next,copies_next,copies_zero,together_skip,← together_assoc]
  refine le_trans ?_ (one_feed P (hL.both hf) x ht)
  have he : remaining fair ((L ⋆ₛ F) ⋆ₛ W) = remaining fair ((L ⋆ₛ W) ⋆ₛ F) := by
    rw [remaining,remaining,together_assoc,together_assoc,hL.tower (hf.both hw) _ entropy_ct,
      hL.tower (hw.both hf) _ entropy_ct]
    exact congrArg (av (out fair L)) (funext fun p =>
      congrArg (fun z => av z entropy) (commute hf hw p))
  change _ ≤ t * first P t * remaining fair ((L ⋆ₛ F) ⋆ₛ W)
  rw [sq,mul_assoc,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht.1 (first_nn P ht))
  refine le_trans (le_of_eq ?_) (one_feed P (hL.both hw) x ht)
  rw [remaining,(hL.both hw).tower (send_chan _ _) _ entropy_ct,commute hL hw]
  rfl

theorem sites_bound (hL : Chan L a) (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P.mean * two P / 2 * ((t * first P t)^2 * pairCost x (evolve L x))
       ≤ P.sites (fun _ => L) (perturb x t) := by
  rw [← two_count,← Selection.Dist.right]
  apply P.α.mono
  intro i
  by_cases hv : P.v i = 2
  · rw [ite_eq_left hv,one_mul,Scheme.root,hv]
    exact two_feeds _ hL x ht
  rw [ite_eq_right hv,zero_mul]
  exact nonnegative _ _

theorem adjust_bound (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P.mean * (-(rho P)/2 * t^2 * pairCost x x) ≤ P.adjust (perturb x t) := by
  apply mul_le_mul_of_nonneg_left _ P.mean_pos.le
  refine le_trans (le_of_eq ?_) (P.ρ.mono fun r => check_estimate (P.j r) x ht)
  rw [show -(rho P)/2*t^2*pairCost x x = rho P * (-1/2*t^2*pairCost x x) by ring,
    rho,← Selection.Dist.right]
  exact P.ρ.eq fun _ => by ring
end Stability
end Codes.Density
