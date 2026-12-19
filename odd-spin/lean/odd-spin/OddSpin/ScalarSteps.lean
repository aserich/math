module
public import OddSpin.RisingWalk

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Stability of each power mean and the deterministic offset -/
open Set Heat Real
variable {X Y : Type} {a h t m C : ℝ} {n : ℕ}

lemma free_map (P : Law X) (f : X → Y) (m : ℝ) (g : Y → ℝ) :
    free (P.map f) m g = free P m (fun z => g (f z)) := by
  simp only [free,norm,Law.map_avg]

lemma free_mono (P : Law X) (hm : 0 ≤ m) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    free P m f ≤ free P m g := by
  rcases hm.eq_or_lt with rfl|h'
  · simp only [free,ite_true]
    exact P.mono fun i => h _
  simp only [free,h'.ne',ite_false]
  apply div_le_div_of_nonneg_right _ h'.le
  apply log_le_log (norm_pos P m f)
  exact P.mono fun _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h _) h'.le)

lemma free_plus (P : Law X) (m : ℝ) (f : X → ℝ) (b : ℝ) :
    free P m (fun x => f x+b) = free P m f+b := by
  by_cases h : m = 0
  · simp [free,h,Law.add]
  have he : norm P m (fun x => f x+b) = exp (m*b)*norm P m f := by
    simp only [norm,mul_add,exp_add,mul_comm _ (exp (m*b)),Law.scale]
  simp only [free,ite_eq_right h,he,log_mul (exp_pos _).ne' (norm_pos _ _ _).ne',log_exp]
  field_simp
  ring

lemma free_error (P : Law X) (hm : 0≤m) {f g : X → ℝ} (h : ∀ x, |f x-g x| ≤ C) :
    |free P m f-free P m g| ≤ C := by
  have he {u v : X → ℝ} (hu : ∀ x, u x-v x ≤ C) : free P m u - free P m v ≤ C := by
    rw [sub_le_iff_le_add',←free_plus]
    exact free_mono _ hm (fun x => sub_le_iff_le_add'.mp (hu x))
  rw [abs_sub_le_iff]
  exact ⟨he (fun x => (abs_sub_le_iff.mp (h x)).1),he (fun x => (abs_sub_le_iff.mp (h x)).2)⟩

lemma dice_eq (m h : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    free (signsLaw h n) m (fun z => f (x+z)) = dice m h n f x := by
  simp only [free,norm,signsLaw_avg,dice]
  rw [walk_shift,walk_shift h x (fun z => exp (m*f z)),add_zero]

lemma stepSize_small (ha : Tiny a) (q : Coeff) : stepSize a q ∈ Icc (0:ℝ) a :=
  ⟨mul_nonneg ha.1.le (sqrt_nonneg _),
    mul_le_of_le_one_right ha.1.le (by simpa using sqrt_le_sqrt q.property.2)⟩

lemma stepSize_sq (a : ℝ) (q : Coeff) : stepSize a q^2 = a^2*q.val := by
  rw [stepSize,mul_pow,sq_sqrt q.property.1]

lemma stepSize_id (he : n*a^2=t) (q : Coeff) : n*(stepSize a q)^2=t*q.val := by
  rw [stepSize_sq,←mul_assoc,he]

lemma offset_estimate (hh : h ∈ Icc (0:ℝ) 1) :
    |offset h-h^2/2| ≤ 2*exp 1*h^3 := by
  have bt : ∀ z, |terminal.w z| ≤ 2 := by
    intro z
    change |-2*tanh z*(1-tanh z^2)| ≤ 2
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (tanh_curv z),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity)
      (by linarith [sq_nonneg (tanh z)] : 1-tanh z^2 ≤ 1)).trans
      (mul_le_of_le_one_right (by norm_num) (abs_tanh_lt_one _).le)
  have h₀ := (leaf_zero bt 0).taylor 0 h
  simp only [zero_add,poly2,terminal,tanh_zero,cosh_zero,log_one,zero_pow (by decide : 2≠0),
    zero_mul,sub_zero,one_mul,mul_one,abs_of_nonneg hh.1] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr hh.2) (by norm_num)) (pow_nonneg hh.1 _))

lemma offset_total (ha : Tiny a) (he : n*a^2=t) (q : Coeff) :
    |n*offset (stepSize a q)-t*q.val/2| ≤ (t*q.val*(2*exp 1))*a := by
  have h := stepSize_small ha q
  have h₁ := offset_estimate ⟨h.1,h.2.trans ha.open.2.le⟩
  have h₂ := stepSize_id he q
  rw [← h₂, mul_div_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans ?_
  rw [show n*(2*exp 1*stepSize a q^3) =
    n*stepSize a q^2*(2*exp 1)*stepSize a q by ring]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)


end
end OddSpin.Layer
