module
public import OnePool.DirectSum

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Repeated
variable {d m k : ℕ} [NeZero d] [NeZero k]
  (v : Fin k → Fin d) (w : Fin k → Fin m) (L : Fin d → Rate Bool)
  {b t : ℝ}

theorem thinned_input (x : Belief) (t : ℝ) (i : Fin k) :
    (typed v w L).received t (common k x) i = blend skipObs ((scheme v w).feed x) t := by
  funext f
  rw [Profile.received,route,uniform_route,Scheme.feed]
  change _ = (1-t) * skipObs f + t * (((Selection.Dist.uniform (Fin k)).image w).E
    (fun r => send ((atCheck w r).card-1) x f))
  rw [Selection.Dist.image_E,← Selection.Dist.left]
  conv_rhs => lhs; rw [← (Selection.Dist.uniform (Fin k)).const ((1-t) * skipObs f)]
  rw [← Selection.Dist.add]
  apply Selection.Dist.eq
  intro j
  simp only [Profile.factors,typed,single_check (check_mem.mpr rfl : j ∈ atCheck w (w j)),
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem thinned_site (x : Belief) (t : ℝ) (a : Fin d) :
    (typed v w L).root t (common k x) a =
      L a ⋆ₛ copies (blend skipObs ((scheme v w).feed x) t) ((scheme v w).v a) := by
  rw [Profile.root,funext (thinned_input v w L x t),Sockets.sites]
  apply congrArg (L a ⋆ₛ ·)
  rw [show (scheme v w).v a = (atCheck v a).card from rfl,← use_copies (atCheck v a)]
  refine congrArg stack (funext fun j => ?_)
  simp [keepFor,typed,check_mem,eq_comm]
  rfl

/-- In the grouped star the untouched checks contribute to the site.
Passing to the bit coordinates cancels these contributions even at t < 1. -/
theorem insertion_eq_bits (r : (typed v w L).Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Belief) :
    insertion (typed v w L).model t (common k x) / log 2 = paperL v w L t x := by
  let P := typed v w L
  have hh (i : Fin m) : H (P.fac i) (common k x) = checkCost (atCheck w i).card x := by
    change H (hard (atCheck w i)) _ = _
    rw [check_div,parityEntropy,sub_sub_cancel,checkCost]
  rw [insertion_eq,r.objective ht,Profile.worth,paperL,Scheme.trialEnergy,
    show (scheme v w).α = Selection.Dist.uniform (Fin d) from rfl,node_sum]
  change ((_ - t * ((∑ j, H (P.fac (w j)) (common k x)) -
    ∑ i, H (P.fac i) (common k x))) + (1-t)*H (stack P.fac) (common k x)) / _ = _
  rw [r.split,by_degree w (fun i => H (P.fac i) (common k x))]
  unfold P at hh ⊢
  simp only [hh,show (typed v w L).prior = fun _ => fair from rfl,thinned_site,sub_mul,one_mul,sum_sub_distrib,mul_assoc]
  have he (f : Fin m → ℝ) :
      ∑ i, (atCheck w i).card * (t*f i) = t * ∑ i, (atCheck w i).card*f i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he (fun i => checkCost (atCheck w i).card x)]
  congr 1
  ring


theorem J_grouped (r : (typed v w L).Good b) (x : Belief) :
    J (typed v w L).model (stage Bool k 1) (common k x) = paperJ v w L x * log 2 := by
  have hh : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hx := insertion_eq_bits v w L r hh x
  rw [insertion_eq,sub_self,zero_mul,add_zero] at hx
  have he : paperL v w L 1 x = paperJ v w L x := by
    unfold paperL paperJ penalty Scheme.trialEnergy Scheme.energy Scheme.root
    simp only [blend_one,mul_one]
    have hi (i : Fin m) : (1 - ((atCheck w i).card:ℝ)) * checkCost (atCheck w i).card x =
        -((((atCheck w i).card:ℝ)-1) * checkCost (atCheck w i).card x) := by ring
    simp only [hi,sum_neg_distrib]
    rw [sub_eq_add_neg]
  exact (div_eq_iff (by positivity : log 2 ≠ 0)).mp (hx.trans he)

/-- Lower estimate from the linear sweep, initially at finite trials and
then for every trial by continuity. No fixed-point theorem is used. -/
theorem sweep_lower (r : (typed v w L).Good b) (x : Belief) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, paperJ v w L x * log 2 - ε ≤
      Sockets.density (typed v w L).model (typed v w L).tag n := by
  let P := typed v w L
  let M := P.model
  let μ := common k x
  let ν := fun m i => (μ i).map (quantize m)
  have hc := r.ready.sound.J_ct (stage_allowed Bool k r.ready.ge
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩))
  have ht : Tendsto ν atTop (𝓝 μ) := tendsto_pi_nhds.mpr fun i => refine_grid (μ i)
  have hp := (hc.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds
    (sub_lt_self (J M (stage Bool k 1) μ) (show 0 < ε/2 by positivity)))
  obtain ⟨m,hm⟩ := hp.exists
  have ham : Aligned P.tag (ν m) := fun _ _ _ => rfl
  have hd := hard_tangent r (fun _ => rfl)
  have hr := OnePool.lower r.ready (finite_test r.ready.fac
    fun i => finite_map (μ i) (quantize m)) (price_support r.ready.fac.toChan hd ham)
    (show 0 < ε/10 by positivity)
  change J M (stage Bool k 1) μ - ε/2 < J M (stage Bool k 1) (ν m) at hm
  rw [← J_grouped v w L r x]
  filter_upwards [hr] with n hn
  rw [OnePool.value M (ν m)] at hm
  linarith only [hn,hm]

/-- Summing the pointwise upper bound along the unscaled insertion
experiment gives Proposition 6 for finite observations. -/
theorem sweep_upper (r : (typed v w L).Good 2)
    {c ε : ℝ} (best : ∀ x, paperJ v w L x ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Sockets.density (typed v w L).model (typed v w L).tag n ≤
      c * log 2 + ε := by
  apply Increment.sum r.ready he
  intro a ha
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨η,hη,hη',hs⟩ := thin ha (show 0 ≤ (k:ℝ)*log 2 by positivity)
  refine ⟨2*η,⟨by positivity,hη'⟩,?_⟩
  intro t ht μ hμ
  obtain ⟨x,rfl⟩ := single hμ
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have hh := insertion_bits v w L (fun i => (r.obs i).toChan) ht' x
  rw [← insertion_eq_bits v w L r ht',div_le_iff₀ hl] at hh
  linarith only [hh,hs,mul_le_mul_of_nonneg_right (best x) hl.le,
    mul_le_mul_of_nonneg_right (show 1-t ≤ 2*η by linarith [ht.1])
      (show 0 ≤ (k:ℝ)*log 2 by positivity)]

end Repeated
end Codes.Density
