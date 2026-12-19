module

public import OddSpin.ReplicaAction

@[expose] public section
open MeasureTheory Set Filter
namespace OddSpin.Replica
noncomputable section

/-!
# Lemma 12.2 and a uniform perturbation estimate

The marginal laws carry exactly the information used by the pair operator.
In term three the old pair is (1,3), and the moment lives on (1,2).
In term four the old pair is (1,2), and the new pair is (3,4).
-/

def form (f : Tr → ℝ) (g : Qu → ℝ) (u v : ℝ → ℝ) :=
  diag.eval (fun _ => 1) u v - 4 * law3.eval f u v + 3 * law4.eval g u v

variable {u v h : ℝ → ℝ} {f : Tr → ℝ} {g : Qu → ℝ} {m Q T C D : ℝ}

lemma diag_upper (hm : 0 ≤ m) (hm' : m ≤ 1) :
    diag.eval (fun _ => 1) (upper m u) v = ∫ t in m..1, u t * v t := by
  rw [← one_mul (∫ t in m..1, u t * v t), ← weighted_tail hm hm' 1,
    intervalIntegral.integral_of_le zero_le_one]
  unfold diag PairLaw.eval
  simp [upper,unit,ite_mul]

lemma centered_product (hu : IntervalIntegrable u volume m 1)
    (huv : IntervalIntegrable (fun t => u t*v t) volume m 1)
    (hz : (∫ t in m..1, u t) = 0) (a b : ℝ) :
    (∫ t in m..1, u t*(a*v t+b)) = a * ∫ t in m..1, u t*v t := by
  simp_rw [show ∀ t, u t * (a*v t+b) = a*(u t*v t)+b*u t by intro t; ring]
  rw [intervalIntegral.integral_add (huv.const_mul _) (hu.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hz]
  ring

/-- The full bilinear identity for bounded measurable inputs, starting
from tree integrals (including new paths branching at an old vertex). -/
theorem replicon (hm : 0 ≤ m) (hm' : m ≤ 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1)
    (hu : Measurable u) (hv : Measurable v) (bu : ∀ t, |u t| ≤ C) (bv : ∀ t, |v t| ≤ D)
    (hz : (∫ t in m..1, u t) = 0) :
    form (ref3 m Q) (ref4 m Q T) (upper m u) v =
      (1-2*Q+T)*(∫ t in m..1, u t * v t) := by
  have iu := interval_bdd hu bu m 1
  have iv := interval_bdd hv bv m 1
  have iuv := interval_bdd (f := fun t => u t * v t) (hu.mul hv) (C := C*D) (fun t => by
    rw [abs_mul]; exact mul_le_mul (bu _) (bv _) (abs_nonneg _) ((abs_nonneg _).trans (bu 0))) m 1
  let I := ∫ s in m..1, v s
  have e₃ : (∫ t in m..1, u t * triple m t Q v) =
      Q/2*(∫ t in m..1, u t*v t) := by
    rw [← centered_product iu iuv hz (Q/2) (Q/2*I)]
    apply io_eq hm'
    intro t ht
    rw [triple_eq hm ht iv]; unfold I; ring
  have e₄ : (∫ t in m..1, u t * quad m t Q T v) =
      T/3*(∫ t in m..1, u t*v t) := by
    rw [← centered_product iu iuv hz (T/3) (((m*Q^2+(4-m)*T)/6)*I)]
    apply io_eq hm'
    intro t ht
    rw [quad_eq hm ht iv Q T]
  rw [form,diag_upper hm hm',eval3_upper hm hm' hQ hu hv bu bv,
    eval4_upper hm hm' hQ hT hu hv bu bv,e₃,e₄]
  ring

lemma upper_square (hm : 0 ≤ m) (hm' : m ≤ 1) (v : ℝ → ℝ) :
    (∫ t in m..1, v t*v t) = sq (upper m v) := by
  rw [← diag_upper hm hm']
  unfold diag PairLaw.eval sq
  simp only [id,one_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold upper
  split <;> ring

lemma upper_bound (hv : Measurable v) (bv : ∀ t, |v t| ≤ D) (m : ℝ) :
    sq (upper m v) ≤ sq v := by
  have hi := bounded (ν := unit) (hv.pow_const 2) (C := D^2) fun s => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bv _) 2
  have hu (x) : upper m v x ^ 2 ≤ v x ^ 2 := by
    unfold upper
    split
    · exact le_rfl
    · simpa using sq_nonneg (v x)
  exact integral_mono (hi.mono' ((upper_meas hv).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hu s))
    hi hu

/-- Using only uniform marginal split times, both response perturbations
and input errors incur costs relative to the square of the displacement. -/
theorem perturbed {κ δ ρ : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1)
    (hv : Measurable v) (bv : ∀ t, |v t| ≤ D) (hh : Measurable h)
    (hz : (∫ t in m..1, v t) = 0)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ᵐ x ∂μ₃, |f x| ≤ 1) (bg : ∀ᵐ x ∂μ₄, |g x| ≤ 1)
    (hk : 0 ≤ κ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ)
    (he : ∀ᵐ t ∂unit, |h t - κ * upper m v t| ≤ δ * |v t|)
    (ef : ∀ᵐ x ∂μ₃, |f x-ref3 m Q x| ≤ ρ)
    (eg : ∀ᵐ x ∂μ₄, m < x.1.1 → |g x-ref4 m Q T x| ≤ ρ) :
    |form f g h v - κ * ((1-2*Q+T) * sq (upper m v))| ≤ 8*(δ+κ*ρ)*sq v := by
  have hi : Integrable (fun s => v s ^ 2) unit :=
    bounded (hv.pow_const 2) (C := D^2) fun s => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bv _) 2
  have hu := upper_meas (m := m) hv
  have bu := Eventually.of_forall (f := ae unit) fun t => upper_abs m t v
  have h1 : ∀ᵐ _ ∂diag.law, |(1:ℝ)| ≤ 1 := Eventually.of_forall fun _ => by simp
  have h₂ := diag.perturb hi hu hv hh measurable_const measurable_const hk hr hd bu he h1 h1
    (Eventually.of_forall fun _ _ => by simpa using hr)
  have h₃ := law3.perturb hi hu hv hh hf ref3_meas hk hr hd bu he bf
    (Eventually.of_forall (ref3_bdd (m := m) hQ)) (by
      filter_upwards [ef] with x hx
      exact fun _ => hx)
  have h₄ := law4.perturb hi hu hv hh hg ref4_meas hk hr hd bu he bg
    (Eventually.of_forall (ref4_bdd (m := m) hQ hT)) (by
      filter_upwards [eg] with x hx
      intro hh'
      exact hx (by by_contra hn; exact hh' (ite_eq_right hn)))
  rw [← upper_square hm hm',← replicon hm hm' hQ hT hv hv bv bv hz,form,form]
  rw [abs_le] at h₂ h₃ h₄ ⊢
  constructor <;> linarith

end
end OddSpin.Replica
