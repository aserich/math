import Processing
import ParityEntropy
open Selection OnePool Real Finset MeasureTheory
noncomputable section
namespace Codes.Pools

def xorPerm (x : Bool) : Equiv.Perm Bool :=
  ⟨fun y => xor x y,fun y => xor x y,by intro y; cases x <;> cases y <;> rfl,
    by intro y; cases x <;> cases y <;> rfl⟩

def xorReport (p : Bias) (x : Bool) := permute (xorPerm x) p

theorem single (p : Bias) : conditionalEntropy OnePool.fair (xorReport p) = entropy p := by
  have he : p true + p false = 1 := by simpa only [Fintype.sum_bool] using p.one
  have hn : (2:ℝ)⁻¹*p true + 2⁻¹*p false = 2⁻¹ := by linarith
  have hn' : (2:ℝ)⁻¹*p false + 2⁻¹*p true = 2⁻¹ := by linarith
  have hf (x : Bool) : OnePool.fair x = (2:ℝ)⁻¹ := by
    change (Fintype.card Bool:ℝ)⁻¹ = _
    simp
  have hr (x y : Bool) : xorReport p x y = p (xor x y) := rfl
  simp only [conditionalEntropy,entropy,Selection.Dist.E,Fintype.sum_bool,hf,hr,
    Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false,hn,hn']
  norm_num
  ring_nf

abbrev Triple := Bias × Bias × Bias

def three (p : Triple) (x : Bool) :=
  (xorReport p.1 x).prod ((xorReport p.2.1 x).prod (xorReport p.2.2 x))

theorem site (p : Triple) :
    conditionalEntropy OnePool.fair (three p) ≤ entropy p.1 := by
  rw [← single]
  apply Codes.MAP.processing _ _ _ (fun a => atom a.1)
  intro x b
  have hc (z : Bool × Bool × Bool) : atom z.1 b = if z.1 = b then (1:ℝ) else 0 := by
    rw [atom_apply]; split <;> simp_all
  have H (q : Bias) : q true + q false = 1 := by simpa only [Fintype.sum_bool] using q.one
  simp [three,hc,Fintype.sum_prod_type,Selection.Dist.prod_apply,mul_ite,← mul_sum,H]

def check (p q : Bias) := (p.prod q).image (fun z => xor z.1 z.2)

theorem lossless (p q : Bias) : entropy (check p q) ≤ entropy p + entropy q := by
  have h (x y : Bool) : p x*q y ≤ check p q (xor x y) := by
    let f := fun z : Bool × Bool => p z.1*q z.2 *
      (if xor z.1 z.2 = xor x y then 1 else 0)
    have h0 (z : Bool × Bool) (_ : z ∈ univ) : 0 ≤ f z := by
      unfold f
      exact mul_nonneg (mul_nonneg (p.nn _) (q.nn _)) (by split <;> simp)
    have he : check p q (xor x y) = ∑ z, f z := by
      simp [check,Selection.Dist.image,Selection.Dist.E,f,Selection.Dist.prod_apply]
      rfl
    rw [he]
    simpa [f] using single_le_sum (f:=f) h0 (mem_univ (x,y))
  rw [entropy,check,Selection.Dist.image_E,Selection.Dist.prod_E,entropy,entropy,← neg_add,neg_le_neg_iff]
  have hi : p.E (fun x => log (p x)) + q.E (fun y => log (q y)) =
      p.E (fun x => q.E fun y => log (p x) + log (q y)) := by
    simp [Selection.Dist.add]
  rw [hi]
  apply sum_le_sum
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  apply mul_le_mul_of_nonneg_left _ (p.nn _)
  apply sum_le_sum
  intro y _
  by_cases hy : q y = 0
  · simp [hy]
  apply mul_le_mul_of_nonneg_left _ (q.nn _)
  dsimp only
  rw [← log_mul hx hy]
  exact log_le_log (mul_pos (lt_of_le_of_ne (p.nn _) (Ne.symm hx))
    (lt_of_le_of_ne (q.nn _) (Ne.symm hy))) (h x y)

theorem bit (p : Bias) : entropy p ≤ log 2 := by
  have hf (x : Bool) : OnePool.fair x = (2:ℝ)⁻¹ := by
    change (Fintype.card Bool:ℝ)⁻¹ = _
    simp
  have h := entropy_le (p:=p) (q:=OnePool.fair) (fun x _ => by rw [hf];norm_num)
  simpa only [hf,log_inv,Selection.Dist.const,neg_neg] using h

/-- Average over six incoming messages. The first independent pair may also
be used in the factor correction since its law is the same at each check. -/
def net (z : Triple × Triple) : ℝ :=
  (conditionalEntropy OnePool.fair (three z.1) + conditionalEntropy OnePool.fair (three z.2) -
  3*(entropy z.1.1 + entropy z.2.1 - entropy (check z.1.1 z.2.1))) / (2 * log 2)

theorem pointwise (z : Triple × Triple) : net z ≤ 1/2 := by
  unfold net
  rw [div_le_iff₀ (by positivity : 0 < 2 * log 2)]
  linarith [site z.1,site z.2,lossless z.1.1 z.2.1,bit (check z.1.1 z.2.1)]

theorem site_ct : Continuous fun p => conditionalEntropy OnePool.fair (three p) := by
  have hd (x : Bool) : Continuous fun p => three p x :=
    Selection.Dist.prod_ct ((permute_ct _).comp continuous_fst)
      (Selection.Dist.prod_ct ((permute_ct _).comp continuous_snd.fst)
        ((permute_ct _).comp continuous_snd.snd))
  have eq (p : Triple) : conditionalEntropy OnePool.fair (three p) =
      ∑ y, weighted OnePool.fair entropy (fun x => OnePool.fair x * three p x y) :=
    sum_congr rfl fun y _ => (mass_log OnePool.fair
      (show 0 ≤ (fun x => OnePool.fair x * three p x y) from
        fun x => mul_nonneg (OnePool.fair.nn _) ((three p x).nn _))).symm
  simp_rw [eq]
  exact continuous_finsetSum _ (fun y _ => (weighted_ct _ entropy_ct).comp
    (continuous_pi fun x => continuous_const.mul
      ((Selection.Dist.continuous_apply y).comp (hd x))))

theorem net_ct : Continuous net := by
  have hd : Continuous fun z : Triple × Triple => check z.1.1 z.2.1 :=
    (Selection.Dist.image_ct _).comp (Selection.Dist.prod_ct continuous_fst.fst continuous_snd.fst)
  exact (((site_ct.comp continuous_fst).add (site_ct.comp continuous_snd)).sub
    (continuous_const.mul (((entropy_ct.comp continuous_fst.fst).add
      (entropy_ct.comp continuous_snd.fst)).sub (entropy_ct.comp hd)))).div_const _

theorem arbitrary (μ : Measure (Triple × Triple)) [IsProbabilityMeasure μ] :
    ∫ z, net z ∂μ ≤ 1/2 := by
  have h : Integrable net μ := net_ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa using integral_mono h (integrable_const (1/2:ℝ)) pointwise

def allOf (p : Bias) : Triple := (p,p,p)

set_option maxHeartbeats 600000 in
theorem attains (x : Bool) : net (allOf (atom x), allOf OnePool.fair) = 1/2 := by
  have hf (b : Bool) : OnePool.fair b = (2:ℝ)⁻¹ := by
    change (Fintype.card Bool:ℝ)⁻¹ = _
    simp
  have hr (q : Bias) (a b : Bool) : xorReport q a b = q (xor a b) := rfl
  have hc : check (atom x) OnePool.fair = OnePool.fair := by
    apply Selection.Dist.ext
    intro b
    change ((atom x).prod OnePool.fair).E (fun z => @ite ℝ (xor z.1 z.2 = b) (Classical.propDecidable _) 1 0) = _
    rw [Selection.Dist.prod_E,hf]
    have ha (u v : Bool) : atom u v = if u = v then (1:ℝ) else 0 := by
      rw [atom_apply]; split <;> simp_all
    cases x <;> cases b <;> norm_num [Selection.Dist.E,Fintype.sum_bool,ha,hf]
  have ha (b : Bool) : atom x b = if x = b then (1:ℝ) else 0 := by
    rw [atom_apply]; split <;> simp_all
  unfold net allOf
  dsimp only
  rw [hc,div_eq_iff (by positivity : 2 * log 2 ≠ 0)]
  cases x <;>
    norm_num [conditionalEntropy,three,hr,Selection.Dist.prod_apply,
      Fintype.sum_prod_type,Fintype.sum_bool,hf,ha,entropy,Selection.Dist.E,log_inv,log_div] <;> ring

end Codes.Pools
