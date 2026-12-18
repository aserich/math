module
public import Erasure.BitConvergence
public import OnePool.StrictSites

@[expose] public section
namespace OnePool.Erasure.Recursion
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section


variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m) (ε : Fin d → ℝ)
def slope (j : ℕ) (x : ℝ) := ((j-1:ℕ):ℝ)*(1-x)^(j-1-1)
def grad (x : ℝ) := (∑ l, slope (count w (w l)) x)/k
def update (x : ℝ) := (∑ a, count v a * (ε a * missed w x ^ (count v a-1)))/k

theorem edge_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (fun z => 1-(1-z)^(j-1)) (slope j x) x := by
  convert ((((hasDerivAt_id' x).const_sub 1).pow (j-1)).const_sub 1) using 1
  simp [slope]

theorem check_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (checkCost j) (j * (x * slope j x)) x := by
  let d := hasDerivAt_id' x
  convert (((d.const_sub 1).pow j).const_sub 1).sub
      ((d.const_mul (j:ℝ)).mul ((d.const_sub 1).pow (j-1))) using 1
  · ext; simp [checkCost]
  simp only [slope,Pi.pow_apply]
  ring

theorem missed_deriv (x : ℝ) : HasDerivAt (missed w) (grad w x) x :=
  (HasDerivAt.fun_sum (u:=univ) (fun l _ => edge_deriv (count w (w l)) x)).div_const _

theorem varied (x : ℝ) : ContinuousAt (update v w ε) x := by
  unfold update
  have he := (missed_deriv w x).continuousAt
  fun_prop

theorem scalar_deriv [NeZero k] (x : ℝ) :
    HasDerivAt (scalar v w ε) (k/(d:ℝ) * grad w x * (update v w ε x - x)) x := by
  let f (i : Fin d) := count v i * (ε i * missed w x ^ (count v i-1))
  have hs (i : Fin d) : HasDerivAt (atBit v w ε i) (f i * grad w x) x := by
    convert ((missed_deriv w x).pow (count v i)).const_mul (ε i) using 1
    · rfl
    dsimp [f]
    ring
  convert ((HasDerivAt.fun_sum (u:=univ) fun i _ => hs i).sub
    (HasDerivAt.fun_sum (u:=univ) fun r _ => check_deriv (count w r) x)).div_const (d:ℝ) using 1
  · rfl
  have ht : (∑ r, count w r * (x * slope (count w r) x)) =
      x * ∑ l, slope (count w (w l)) x := by
    rw [mul_sum]
    exact (by_degree w fun r => x*slope (count w r) x).symm
  rw [← sum_mul,ht,grad,update]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  dsimp [f]
  by_cases hd : (d:ℝ) = 0
  · simp [hd]
  field_simp

variable [NeZero k] {x : ℝ}

theorem prob_avg (f : Fin k → ℝ) (hf : ∀ i, f i ∈ Probability) :
    (∑ i, f i)/(k:ℝ) ∈ Probability := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hf i).1) hk.le,(div_le_iff₀ hk).mpr ?_⟩
  exact (sum_le_sum (s:=univ) (fun i _ => (hf i).2)).trans_eq (by simp)

theorem maps (he : ∀ i, ε i ∈ Probability) (hx : x ∈ Probability) :
    update v w ε x ∈ Probability := by
  have hy : missed w x ∈ Probability := by
    refine prob_avg _ fun i => ?_
    have h : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h (sub_le_self _ hx.1)),
      sub_le_self _ (pow_nonneg h _)⟩
  rw [update,show (∑ a, count v a * (ε a * missed w x ^ (count v a-1))) =
    ∑ i, ε (v i)*missed w x ^ (count v (v i)-1) from
    (by_degree v (fun a => ε a * missed w x ^ (count v a-1))).symm]
  exact prob_avg _ fun i => ⟨mul_nonneg (he _).1 (pow_nonneg hy.1 _),
    (mul_le_of_le_one_left (pow_nonneg hy.1 _) (he _).2).trans (pow_le_one₀ hy.1 hy.2)⟩

theorem grad_pos (h : ∃ r, 2 ≤ count w r) (hx : x < 1) : 0 < grad w x := by
  obtain ⟨r,hr⟩ := h
  have ha : 0 < 1 - x := sub_pos.mpr hx
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (atCheck w r).card from lt_of_lt_of_le (by norm_num) hr)
  refine div_pos (sum_pos' (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha.le _))
    ⟨j,mem_univ _,?_⟩) (Nat.cast_pos.mpr (NeZero.pos _))
  change 0 < slope (count w (w j)) x
  rw [(mem_filter.mp hj).2]
  exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)) (pow_pos ha _)

/-- The argument also covers an endpoint with vanishing derivative by
using the sign on a neighboring open interval. -/
theorem all_fixed [NeZero d] (he : ∀ i, ε i ∈ Probability) (hc : ∃ r, 2 ≤ count w r)
    (hx : x ∈ Probability) (hm : ∀ z ∈ Probability, scalar v w ε z ≤ scalar v w ε x) :
    update v w ε x = x := by
  have hd : 0 < (k:ℝ) / d := div_pos (Nat.cast_pos.mpr (NeZero.pos _))
    (Nat.cast_pos.mpr (NeZero.pos _))
  have ct : Continuous (scalar v w ε) := continuous_iff_continuousAt.mpr fun t =>
    (scalar_deriv v w ε t).continuousAt
  have hr := maps v w ε he hx
  rcases lt_trichotomy (update v w ε x) x with h|h|h
  · have hm' : {z | update v w ε z < z} ∈ 𝓝 x :=
      (varied v w ε x).eventually_lt continuousAt_id h
    obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm'
    obtain ⟨t,ht,htx⟩ := exists_between (max_lt hl (hr.1.trans_lt h))
    have ha : StrictAntiOn (scalar v w ε) (Set.Icc t x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ct.continuousOn
      rw [interior_Icc]
      intro z hz
      have hz' : update v w ε z < z := hs
        ⟨(le_max_left _ _).trans_lt (ht.trans hz.1),hz.2.trans hu⟩
      rw [(scalar_deriv v w ε z).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hd (grad_pos _ hc (hz.2.trans_le hx.2)))
        (sub_neg.mpr hz')
    exact False.elim ((ha (Set.left_mem_Icc.mpr htx.le) (Set.right_mem_Icc.mpr htx.le)
      htx).not_ge (hm _ ⟨(le_max_right _ _).trans ht.le,htx.le.trans hx.2⟩))
  · exact h
  · have hm' : {z | z < update v w ε z} ∈ 𝓝 x :=
      continuousAt_id.eventually_lt (varied v w ε x) h
    obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm'
    obtain ⟨t,hxt,ht⟩ := exists_between (lt_min hu (h.trans_le hr.2))
    have hm'' : StrictMonoOn (scalar v w ε) (Set.Icc x t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ct.continuousOn
      rw [interior_Icc]
      intro z hz
      have hz' : z < update v w ε z := hs ⟨hl.trans hz.1,hz.2.trans_le
        (ht.le.trans (min_le_left _ _))⟩
      rw [(scalar_deriv v w ε z).deriv]
      exact mul_pos (mul_pos hd (grad_pos _ hc
        (hz.2.trans_le (ht.le.trans (min_le_right _ _))))) (sub_pos.mpr hz')
    exact False.elim ((hm'' (Set.left_mem_Icc.mpr hxt.le) (Set.right_mem_Icc.mpr hxt.le)
      hxt).not_ge (hm _ ⟨hx.1.trans hxt.le,ht.le.trans (min_le_right _ _)⟩))

theorem unary (h : ∀ r, count w r ≤ 1) (he : ∀ i, ε i ∈ Probability) :
    (∀ x y, scalar v w ε x = scalar v w ε y) ∧
    ∃ z ∈ Probability, update v w ε z = z := by
  have hh (t) : grad w t = 0 := by simp [grad,slope,fun i => Nat.sub_eq_zero_of_le (h i)]
  refine ⟨is_const_of_deriv_eq_zero (fun t => (scalar_deriv v w ε t).differentiableAt)
    (fun t => by rw [(scalar_deriv v w ε t).deriv,hh];ring),?_⟩
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc' (a:=(0:ℝ)) zero_le_one
    (show ContinuousOn (fun z => update v w ε z - z) Probability from
      (continuous_iff_continuousAt.mpr fun z => (varied v w ε z).sub continuousAt_id).continuousOn)
    (show (0:ℝ) ∈ _ from ⟨sub_nonpos.mpr (maps v w ε he (x:=1) (by simp [Probability])).2,
      sub_nonneg.mpr (maps v w ε he (x:=0) (by simp [Probability])).1⟩)
  exact ⟨z,hz,sub_eq_zero.mp hf⟩
end
end OnePool.Erasure.Recursion
