module
public import Selection.Compare
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q r : Dist S} {μ ν ξ : Trial S}
  {a b : ℝ} {f g : Dist S → ℝ} {u v : S → ℝ}

def Comb (a b : ℝ) (p q r : Dist S) : Prop := ∀ i, r i = a * p i + b * q i

theorem Comb.average (h : Comb a b p q r) (v : S → ℝ) :
    r.E v = a * p.E v + b * q.E v := by
  simp only [Dist.E,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [h i]; ring

/-- Continuous convex tests on the compact simplex. -/
structure CTest (f : Dist S → ℝ) : Prop where
  ct : Continuous f
  mix : ∀ {p q r : Dist S} {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    Comb a b p q r → f r ≤ a * f p + b * f q

theorem c_const (c : ℝ) : CTest (fun _ : Dist S => c) :=
  ⟨continuous_const,fun _ _ h _ => by rw [← add_mul,h,one_mul]⟩

theorem c_aff (i : S) (c d : ℝ) : CTest (fun p : Dist S => c * p i + d) := by
  refine ⟨(continuous_const.mul (Dist.continuous_apply i)).add continuous_const,?_⟩
  intro p q r a b _ _ h he
  rw [he i]
  nlinarith [congrArg (· * d) h]

theorem CTest.add (h : CTest f) (j : CTest g) : CTest (fun p => f p + g p) := by
  refine ⟨h.ct.add j.ct,?_⟩
  intro p q r a b ha hb he h'
  linarith [h.mix ha hb he h',j.mix ha hb he h']

theorem CTest.maximum (h : CTest f) (j : CTest g) :
    CTest (fun p => max (f p) (g p)) := by
  refine ⟨h.ct.max j.ct,?_⟩
  intro p q r a b ha hb he h'
  apply max_le
  · exact (h.mix ha hb he h').trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  exact (j.mix ha hb he h').trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

theorem phi_mix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    phi (a*x + b*y) ≤ a * phi x + b * phi y := by
  have h := strictConvexOn_mul_log.convexOn.2
    (show x ∈ Set.Ici 0 from hx) hy ha hb he
  simp only [smul_eq_mul] at h
  unfold phi
  linarith

theorem c_ridge (hv : 0 ≤ v) : CTest (ridge v) where
  ct := ridge_p v
  mix := by
    intro p q r a b ha hb he h
    rw [ridge,h.average]
    exact phi_mix (p.nonneg hv) (q.nonneg hv) ha hb he

theorem phi_nn (ha : 0 ≤ a) : 0 ≤ phi a := by
  rcases ha.eq_or_lt with he|hp
  · simp [← he,phi]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) ha
  rw [log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at h
  unfold phi
  linarith

theorem c_perspective (p : Dist S) (hf : CTest f) :
    ConvexOn ℝ (Set.Ici 0) (weighted p f) := by
  refine ⟨convex_Ici _,?_⟩
  intro u hu v hv a b ha hb _
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  let w := a • u + b • v
  have hw : 0 ≤ w := add_nonneg (smul_nonneg ha hu) (smul_nonneg hb hv)
  have he : total w = a * total u + b * total v := by
    rw [total_add,total_scale,total_scale]
  rw [weighted_eq p _ hw,weighted_eq p _ hu,weighted_eq p _ hv,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← mul_assoc b]
  rcases (total_nn hw).eq_or_lt with hz|hp
  · have h1 : a * total u = 0 := by
      linarith [mul_nonneg ha (total_nn hu), mul_nonneg hb (total_nn hv)]
    have h2 : b * total v = 0 := by linarith
    change total w * _ ≤ _
    rw [← hz,h1,h2]
    simp
  have hs : a * total u / total w + b * total v / total w = 1 := by
    rw [← add_div,← he,div_self hp.ne']
  have hc : Comb (a * total u / total w) (b * total v / total w)
      (posterior p u) (posterior p v) (posterior p w) := by
    intro i
    rw [post_apply p hw hp,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
      mul_assoc,mul_assoc b,post_mul p hu,post_mul p hv]
    rfl
  have h := mul_le_mul_of_nonneg_left (hf.mix
    (div_nonneg (mul_nonneg ha (total_nn hu)) hp.le)
    (div_nonneg (mul_nonneg hb (total_nn hv)) hp.le) hs hc) hp.le
  rwa [mul_add,← mul_assoc,← mul_assoc (total w),mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne'] at h

theorem bary_jensen (h : Bary p μ) (hf : CTest f) : f p ≤ av μ f := by
  let m : Measure (Dist S) := μ
  let X : Dist S → S → ℝ := fun q => q
  have hc : Continuous X := continuous_subtype_val
  have hi : Integrable X m := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ q, X q ∂m) = p := by
    funext i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).integral_comp_comm
      hi).symm.trans (h i)
  have hg : Integrable (weighted p f ∘ X) m :=
    ((weighted_ct p hf.ct).comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : ∀ᵐ q ∂m, X q ∈ Set.Ici 0 := Eventually.of_forall fun q => q.nn
  have hj := (c_perspective p hf).map_integral_le (weighted_ct p hf.ct).continuousOn
    isClosed_Ici hn hi hg
  rw [he,weighted_dist] at hj
  simpa only [X,m,av,weighted_dist] using hj

end
end Selection

