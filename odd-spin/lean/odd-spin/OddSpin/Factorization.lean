module
public import OddSpin.PositiveLevels

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Independent factors in the finite-level log-mean recursion
Only the edge corrections factorize. The two products in the site
term share the same inputs and are averaged before the logarithm. -/
open Real
variable {A : Type} [MeasurableSpace A] [Zero A] {μ : Measure A} [IsProbabilityMeasure μ]
  {ms : List ℝ} {n : ℕ} {l r : ℝ}

lemma moment_pos (μ : Measure A) [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    (hp : ∀ t ∈ ms, 0<t) {f : (ℕ → A) → ℝ} (hf : Measurable f)
    (hb : ∀ z, f z ∈ Icc l r) :
    0 < ∫ w, exp (m * roll μ ms (fun z => f (join w z))) ∂μ := by
  let g (w) := roll μ ms (fun z => f (join w z))
  have hg : Measurable g := roll_meas μ _ (g:=fun u z => f (join u z))
    (hf.comp (measurable_join measurable_fst measurable_snd))
  have hi (w) : g w ∈ Icc l r :=
    roll_mem μ hp (hf.comp (by fun_prop)) (fun _ => hb _)
  have he := int_mem μ (f := fun w => exp (m*g w)) (x:=exp (m*l)) (y:=exp (m*r))
    (hg.const_mul m).exp (fun w => ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi w).1 hm.le),
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi w).2 hm.le)⟩)
  exact (exp_pos _).trans_le he.1

lemma roll_shift (μ : Measure A) [IsProbabilityMeasure μ]
    (hp : ∀ t ∈ ms, 0<t) {f : (ℕ → A) → ℝ} (hf : Measurable f)
    (hb : ∀ z, f z ∈ Icc l r) (C : ℝ) :
    roll μ ms (fun z => C + f z) = C + roll μ ms f := by
  induction ms generalizing f with
  | nil => rfl
  | cons m ms ih =>
    have hm := hp m List.mem_cons_self
    have hs := fun v (hv : v ∈ ms) => hp v (List.mem_cons_of_mem _ hv)
    have h (u) := ih hs (f:=fun z => f (join u z)) (hf.comp (by fun_prop)) (fun _ => hb _)
    rw [roll,roll]
    simp_rw [h,mul_add,exp_add]
    rw [integral_const_mul,log_mul (exp_pos _).ne' (moment_pos μ hm hs hf hb).ne',log_exp]
    field_simp

lemma independent_roll (μ : Measure A) [IsProbabilityMeasure μ] (hp : ∀ t ∈ ms, 0 < t)
    (f : Fin n → (ℕ → A) → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i z, f i z ∈ Icc l r) :
    roll (Measure.pi fun _ : Fin n => μ) ms (fun z => ∑ i, f i (fun j => z j i)) =
      ∑ i, roll μ ms (f i) := by
  induction ms generalizing f with
  | nil => rfl
  | cons m ms ih =>
    have hm := hp m List.mem_cons_self
    have hs := fun v (hv : v ∈ ms) => hp v (List.mem_cons_of_mem _ hv)
    let G (i : Fin n) (w : A) := exp (m * roll μ ms (fun z => f i (join w z)))
    have he (u : Fin n → A) :
        exp (m * roll (Measure.pi fun _ : Fin n => μ) ms
          (fun z => ∑ i, f i (fun j => join u z j i))) = ∏ i, G i (u i) := by
      have h := ih hs (fun i z => f i (join (u i) z)) (fun i => (hf i).comp (by fun_prop))
        (fun i z => hb i _)
      have hd (z : ℕ → Fin n → A) (i : Fin n) :
          (fun j => join u z j i) = join (u i) (fun j => z j i) := by
        funext j;cases j <;> rfl
      simp only [hd]
      rw [h,Finset.mul_sum,exp_sum]
    rw [roll]
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod G, Real.log_prod (fun i _ =>
      (moment_pos μ hm hs (hf i) (hb i)).ne'),Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (roll.eq_2 ..).symm


end
end OddSpin.Literal
