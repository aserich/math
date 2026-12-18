module
public import UE.Orientation
public import UE.CubicBounds
public import UE.DegreeConvention

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


/-- The expected excess per vertex. The value at zero is immaterial. -/
def meanDefect (k : ℕ) (c : ℝ) (n : ℕ) :=
  if hn : 0 < n then
    letI : NeZero n := ⟨hn.ne'⟩
    (draw (Fin n) k (atRate c n)).E (hall 1) / n
  else 0

theorem limiting_excess (hk : 3 ≤ k) (hc : 0 ≤ c) :
    Tendsto (meanDefect k c) atTop (𝓝 (excessLimit k c)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [excess_mean hk hc (atRate_law hc) (half_pos he),
    eventually_gt_atTop 0] with n hh hn
  have : NeZero n := ⟨hn.ne'⟩
  have hb := hh (uniformLaw (Fin n)) (by simpa only [Fintype.card_fin] using
    (flat_unif (V:=Fin n)))
  rw [volume_zero] at hb
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.dist_eq, meanDefect,dite_eq_left hn,div_sub' hn'.ne',
    abs_div,abs_of_pos hn',div_lt_iff₀ hn']
  rw [mul_comm (n:ℝ)]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hn')

theorem minimum_ratio (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) :
    IsLeast ((fun t => price t / t^k) '' Set.Ioc (0:ℝ) 1) (density k z) := by
  have hn : 0 < k := by omega
  constructor
  · exact ⟨survival z,⟨(surv hz).1,(surv hz).2.le⟩,
      (div_eq_iff (pow_pos (surv hz).1 _).ne').mpr (root_touch hn hz he).symm⟩
  rintro _ ⟨p,hp,rfl⟩
  exact (le_div_iff₀ (pow_pos hp.1 _)).mpr ((root_safe hn hz he).2 p ⟨hp.1.le,hp.2⟩)

theorem maximal_branch (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y) :
    IsGreatest (Predicate.solutionsAt k (k*density k y)) (survival y) := by
  let d := k*density k y
  have hp := hz.trans hy
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hye : y = d * survival y^(k-1) := by
    have := (surv hp).1
    unfold d density
    field_simp
  have hs := surv hp
  refine ⟨⟨⟨hs.1.le,hs.2.le⟩,congrArg survival hye⟩,?_⟩
  rintro p ⟨_,hh⟩
  change p = survival (d*p^(k-1)) at hh
  by_contra! h
  have h' := surv_inc.lt_iff_lt.mp (h.trans_eq hh)
  have hl := Predicate.degree_eq (d:=d) hk (hp.trans h') (by rw [← hh])
  have hi := density_inc hk (show UpperBranch k z from ⟨hz,he.ge⟩) hy.le (hy.trans h').le h'
  exact (mul_lt_mul_of_pos_left hi hkp).ne hl.symm

def iterate (k : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => survival (k*c*(iterate k c t)^(k-1))

theorem iteration_limit (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y) :
    Tendsto (iterate k (density k y)) atTop (𝓝 (survival y)) := by
  let u := iterate k (density k y)
  let T (p : ℝ) := survival (k*density k y*p^(k-1))
  have hl := maximal_branch hk hz he hy
  have hx : T (survival y) = survival y := hl.1.2.symm
  have hpos := density_pos (by omega : 0 < k) (hz.trans hy)
  have hsurv := (surv (hz.trans hy)).1
  have hstep {a b : ℝ} (ha : 0 ≤ a) (hh : a ≤ b) : T a ≤ T b :=
    surv_inc.monotone (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hh _) (by positivity))
  have hu (i : ℕ) : survival y ≤ u i := by
    induction i with
    | zero => exact (surv (hz.trans hy)).2.le
    | succ i ih => exact hx.ge.trans (hstep hsurv.le ih)
  have hm : Antitone u := by
    apply antitone_nat_of_succ_le
    intro i
    induction i with
    | zero => exact sub_le_self _ (exp_pos _).le
    | succ i ih => exact hstep (hsurv.le.trans (hu _)) ih
  have hb : survival y ∈ lowerBounds (Set.range u) := by
    rintro _ ⟨i,rfl⟩
    exact hu i
  have ht := tendsto_atTop_ciInf hm ⟨_,hb⟩
  have h0 := le_ciInf hu
  have hc : Continuous T := by unfold T survival; fun_prop
  have hf : T (⨅ i, u i) = ⨅ i, u i :=
    tendsto_nhds_unique ((hc.tendsto _).comp ht) (ht.comp (tendsto_add_atTop_nat 1))
  have hu' : (⨅ i, u i) ≤ survival y :=
    hl.2 ⟨⟨hsurv.le.trans h0,ciInf_le ⟨_,hb⟩ 0⟩,hf.symm⟩
  rwa [le_antisymm hu' h0] at ht


theorem cubic_fractions (hz : 0 < z) (he : truncMean z = 3) :
    0.8834 < survival z ∧ survival z < 0.8835 ∧
    0.6328 < 1-(1+z)*exp (-z) ∧ 1-(1+z)*exp (-z) < 0.6329 := by
  obtain ⟨hl,hu,_⟩ := Predicate.intermediate hz he
  have hL := Predicate.exp_bounds.1.trans (exp_lt_exp.mpr hl)
  have hU := (exp_lt_exp.mpr hu).trans Predicate.exp_bounds.2
  rw [survival,exp_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

