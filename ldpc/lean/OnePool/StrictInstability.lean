module
public import OnePool.SiteQuadratic

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

/-- An actual probability law with strictly positive conditional-entropy
potential whenever the linear stability parameter exceeds one. This
argument uses damped degree-two experiments, not a Gaussian ansatz. -/
theorem unstable (hL : Chan L a) (hu : 1 < kappa P * bh (out fair L)) :
    ∃ x, 0 < P.bethe (fun _ => L) x := by
  have hp : 0 < kappa P := lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ 1) <|
    hu.trans_le (mul_le_of_le_one_right (mul_nonneg (two_nn P) (rho_nn P))
      (bh_range _).2)
  have hr : 0 < rho P := (pos_of_mul_pos_right hp (two_nn P))
  obtain ⟨x,hx⟩ := profitable hL hp hu
  let f := fun t => two P * (first P t)^2 * pairCost x (evolve L x)
  have hc : Continuous f :=
    (continuous_const.mul ((first_ct P).pow _)).mul continuous_const
  have hf : rho P * pairCost x x < f 0 := by
    dsimp [f]
    rw [first_zero]
    exact (mul_lt_mul_of_pos_left hx hr).trans_eq (by unfold kappa; ring)
  have hu' : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), rho P * pairCost x x < f t :=
    hc.continuousWithinAt.eventually (eventually_gt_nhds hf)
  obtain ⟨t,ht,ht',h⟩ := (eventually_mem_nhdsWithin.and (hu'.and he)).exists
  have ht0 : 0 < t := ht
  have hi : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht0.le,le_of_lt ht'⟩
  refine ⟨perturb x t,lt_of_lt_of_le ?_ (add_le_add (sites_bound P hL x hi)
    (adjust_bound P x hi))⟩
  have hm := P.mean_pos
  exact (mul_pos (show 0 < P.mean*t^2/2 by positivity)
    (sub_pos.mpr (show rho P * pairCost x x < f t from h))).trans_eq (by dsimp [f];ring)


theorem check_perf (j : ℕ) : parityEntropy perfect j = 0 := by
  have he : checkCost j perfect = log 2 := (cost_series j perfect).unique
    (ones.congr_fun fun i => by rw [perfect_moment,one_pow,mul_one])
  exact sub_eq_zero.mpr he.symm

theorem check_blank {j : ℕ} (hj : 0 < j) : parityEntropy (pureLaw fair) j = log 2 := by
  have he : checkCost j (pureLaw fair) = 0 := (cost_series _ _).unique
    ((hasSum_zero (β:=ℕ) (α:=ℝ)).congr_fun fun i => by rw [moment_zero,zero_pow hj.ne',mul_zero])
  exact sub_eq_self.mpr he

theorem perfect_site (hL : Chan L a) (n : ℕ) :
    remaining fair (L ⋆ₛ copies (P.feed perfect) (n+1)) = 0 := by
  rw [copies_succ,← together_assoc,remaining,
      (hL.both (P.repeats _ _)).tower (P.feed_chan _) _ entropy_ct]
  change av _ (fun p => remaining p (P.feed perfect)) = 0
  rw [mixture,← P.ρ.const 0]
  exact P.ρ.eq fun _ => (residual_series _ _ _).unique
    (hasSum_zero.congr_fun fun i => by simp [perfect_moment])

theorem perfect_value (hL : Chan L a) (hv : ∀ i, 0 < P.v i) :
    P.bethe (fun _ => L) perfect = 0 := by
  have he (i : A) : remaining fair (P.root (fun _ => L) perfect i) = 0 := by
    rw [Scheme.root,← Nat.sub_add_cancel (hv i)]
    apply perfect_site P hL
  simp [Scheme.bethe,Scheme.sites,he,Scheme.adjust,OnePool.correction,check_perf,Selection.Dist.const]

theorem blank_site (hL : Chan L a) (hj : ∀ i, 0 < P.j i) (n : ℕ) :
    remaining fair (L ⋆ₛ copies (P.feed (pureLaw fair)) n) = remaining fair L := by
  induction n with
  | zero => simp [together_skip]
  | succ n ih =>
    refine Eq.trans ?_ ih
    rw [copies_succ,← together_assoc,remaining,
        (hL.both (P.repeats _ _)).tower (P.feed_chan _) _ entropy_ct]
    change av _ (fun p => remaining p (P.feed (pureLaw fair))) = remaining _ _
    rw [mixture]
    refine (P.ρ.eq (g:=fun _ => remaining fair (L ⋆ₛ copies (P.feed (pureLaw fair)) n))
      fun r => ?_).trans (P.ρ.const _)
    exact (residual_series _ _ _).unique ((entropy_series _).congr_fun
      fun i => by simp [zero_pow (hj r).ne'])

/-- Unpunctured design rate. -/
def designRate := 1 - P.mean * P.ρ.E (fun r => 1 / (P.j r + 1:ℝ))

theorem all_erased (hL : Chan L a) (hj : ∀ i, 0 < P.j i)
    (he : remaining fair L = log 2) :
    P.bethe (fun _ => L) (pureLaw fair) = designRate P * log 2 := by
  have he' (i : A) : remaining fair (P.root (fun _ => L) (pureLaw fair) i) = log 2 :=
    (blank_site P hL hj _).trans he
  have ha (r : R) : OnePool.correction (pureLaw fair) (P.j r + 1) / (P.j r + 1:ℝ) =
      1 / (P.j r + 1:ℝ) * -log 2 := by
    rw [OnePool.correction,Nat.add_sub_cancel,check_blank (hj r),check_blank (Nat.succ_pos _)]
    push_cast
    ring
  simp_rw [Scheme.bethe,Scheme.sites,he',Selection.Dist.const,Scheme.adjust,ha]
  rw [Selection.Dist.right,designRate]
  ring
end Stability
end Codes.Density
