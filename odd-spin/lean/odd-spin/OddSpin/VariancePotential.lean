module
public import OddSpin.DenseStability

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # The strict dense barrier in the variance coordinate

The construction uses q as parameter. The potential in the manuscript
uses t = c q^k instead; the factor two is from its normalization.
-/
variable {k : ℕ} {m : Coeff} {v c q : ℝ}

def potential (k : ℕ) (c : ℝ) (m : Coeff) (v s : ℝ) :=
  (∫ t in (0:ℝ)..s, gamma m v t - (t/c)^((k:ℝ)⁻¹))/2

lemma variance_change (hk : 0 < k) (hc : 0 < c) (hq : 0 < q) :
    2 * potential k c m v (c*q^k) = wall k c m v q := by
  let r : ℝ := (k:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hg : Continuous (gamma m v) :=
    continuous_gamma continuous_const continuous_const continuous_id
  have hz : Continuous (fun t : ℝ => (t/c)^r) :=
    (continuous_id.div_const c).rpow_const (fun _ => Or.inr hr.le)
  have he : (∫ t in (0:ℝ)..c*q^k, (t/c)^r) =
      (∫ t in (0:ℝ)..c*q^k, t^r / c^r) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by positivity)] at ht
    exact Real.div_rpow ht.1 hc.le _
  have hx : (c*q^k)^r = c^r*q := by
    rw [Real.mul_rpow hc.le (by positivity),Real.pow_rpow_inv_natCast hq.le hk.ne']
  change 2 * ((∫ t in (0:ℝ)..c*q^k, gamma m v t - (t/c)^r)/2) = _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hz.intervalIntegrable _ _),
    he,intervalIntegral.integral_div,integral_rpow (Or.inl (by linarith : -1<r)),
    Real.zero_rpow (by linarith : r+1 ≠ 0),Real.rpow_add (by positivity : 0<c*q^k),
    hx,Real.rpow_one,sub_zero,wall,total]
  congr 1
  rw [pow_succ]
  unfold r
  field_simp
  exact add_comm ..

theorem Reference.variance_support (A : Reference k) (hk : 0 < k) :
    potential k A.c A.m A.v A.v = 0 ∧
    ∀ s ∈ Ioc (0:ℝ) A.c, s ≠ A.v → potential k A.c A.m A.v s < 0 := by
  have hc := A.hc
  have he := variance_change (m:=A.m) (v:=A.v) hk hc A.hq.1
  rw [A.cut,A.contact] at he
  refine ⟨by linarith,?_⟩
  intro s hs hne
  let y := (s/A.c)^((k:ℝ)⁻¹)
  have hs₀ := hs.1
  have hy : y ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold y; positivity,Real.rpow_le_one (by positivity) ((div_le_one hc).mpr hs.2)
      (by positivity)⟩
  have hs' : A.c*y^k = s := by
    unfold y; rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne']; field_simp
  have hy' : y ≠ A.q := by
    intro heq
    exact hne (hs'.symm.trans (by rw [heq,A.cut]))
  have h := (variance_change (m:=A.m) (v:=A.v) hk hc hy.1).trans_lt (A.strict y hy hy')
  rw [hs'] at h
  linarith


/-- Lemma 11.1, with p the full arity and the inequality tested
at every variance in the interval, including the right endpoint. -/
theorem strict_one_step (p : ℕ) (hp : 3 ≤ p) :
    ∃ (A : Reference (p-1)),
      (∀ y, CDF y → cost (p-1) A.c A.star ≤ cost (p-1) A.c y) ∧
      (∀ y, CDF y → cost (p-1) A.c y = cost (p-1) A.c A.star → y =ᵐ[Replica.unit] A.star) ∧
      A.v = A.c*A.q^(p-1) ∧
      potential (p-1) A.c A.m A.v A.v = 0 ∧
      (∀ s ∈ Ioc (0:ℝ) A.c, s ≠ A.v → potential (p-1) A.c A.m A.v s < 0) ∧
      A.q = gaussianMoment A.m A.v 1 ∧
      A.c * ((p:ℝ)-1) * A.q^(p-2) * atMoment A.m A.v < 1 := by
  obtain ⟨A,hm,hu,_⟩ := dense_point (p-1) (by omega)
  obtain ⟨he,h⟩ := A.variance_support (by omega)
  refine ⟨A,hm,hu,A.cut.symm,he,h,A.tilt.symm,?_⟩
  have ht := A.stable
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),Moment.Stable,Moment.slope,← mul_assoc] at ht
  exact ht

end
end OddSpin.Heat
