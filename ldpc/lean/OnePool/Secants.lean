module
public import OnePool.Hybrid

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

/- The coefficient of a single even moment in the secant, including
the check correction. The second experiment is the hybrid cavity law. -/
def term (j : ℕ) (u v x : Belief) (i : ℕ) (q : Belief × Belief) : ℝ :=
  coeff i * (moment v i - moment u i) *
    (moment q.2 i * geom j (moment x i) (moment q.1 i) -
      j / (j+1:ℝ) * geom (j+1) (moment x i) (moment q.1 i))

def secant (j : ℕ) (u v x y p : Belief) :=
  ∑' i, term j u v x i (y,p)

theorem term_bdd (j : ℕ) (u v x : Belief) (i : ℕ) (q : Belief × Belief) :
    ‖term j u v x i q‖ ≤ coeff i * (j:ℝ) := by
  obtain ⟨hu,hu'⟩ := moment_range u i
  obtain ⟨hv,hv'⟩ := moment_range v i
  obtain ⟨hp,hp'⟩ := moment_range q.2 i
  obtain ⟨h,h'⟩ := geom_bounds j (moment_range x i) (moment_range q.1 i)
  obtain ⟨g,g'⟩ := geom_bounds (j+1) (moment_range x i) (moment_range q.1 i)
  have he := mul_le_mul hp' h' h zero_le_one
  have hc := mul_le_mul_of_nonneg_left g' (show (0:ℝ) ≤ j / (j+1:ℝ) by positivity)
  rw [Nat.cast_succ,div_mul_cancel₀ _ (by positivity)] at hc
  rw [term,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (coeff_pos i)]
  refine mul_le_mul (mul_le_of_le_one_right (coeff_pos i).le (abs_le.mpr
    ⟨by linarith,by linarith⟩)) (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _) (coeff_pos _).le
  · linarith [mul_nonneg hp h]
  · linarith [mul_nonneg (show (0:ℝ) ≤ j / (j+1:ℝ) by positivity) g]

theorem term_sum (j : ℕ) (u v x y p : Belief) :
    HasSum (fun i => term j u v x i (y,p)) (secant j u v x y p) :=
  (Summable.of_norm_bounded (coeff_sum.mul_right (j:ℝ)) fun i =>
    term_bdd j u v x i (y,p)).hasSum

theorem secant_ct (j : ℕ) (u v x : Belief) :
    Continuous fun q : Belief × Belief => secant j u v x q.1 q.2 := by
  refine continuous_tsum (f:=term j u v x) (fun i => ?_) (coeff_sum.mul_right (j:ℝ))
    (term_bdd j u v x)
  exact continuous_const.mul ((((moment_ct i).comp continuous_snd).mul
    (geom_ct continuous_const ((moment_ct i).comp continuous_fst) j)).sub
    (continuous_const.mul (geom_ct continuous_const ((moment_ct i).comp continuous_fst) _)))

def gradient (j : ℕ) (u v x p : Belief) (i : ℕ) :=
  coeff i * (j:ℝ) * moment x i ^ (j-1) * (moment v i - moment u i) *
    (moment p i - moment x i)

theorem diagonal_series (j : ℕ) (u v x p : Belief) :
    HasSum (gradient j u v x p) (secant j u v x x p) := by
  refine (term_sum j u v x x p).congr_fun fun i => ?_
  simp only [gradient,term,geom_diag,Nat.add_sub_cancel,Nat.cast_succ]
  rw [← mul_assoc (j/(j+1:ℝ)), div_mul_cancel₀ _ (by positivity)]
  cases j with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem secant_eq (j : ℕ) (u v x y p : Belief) (d : ℝ)
    (hd : ∀ i, moment y i - moment x i = d * (moment v i - moment u i)) :
    kernel j y p - kernel j x p - j/(j+1:ℝ) * (checkCost (j+1) y - checkCost (j+1) x)
      = d * secant j u v x y p := by
  refine (((kernel_series j y p).sub (kernel_series j x p)).sub
    (((cost_series (j+1) y).sub (cost_series (j+1) x)).mul_left (j/(j+1:ℝ)))).unique
      (((term_sum j u v x y p).mul_left d).congr_fun (fun i => ?_))
  simp only [term,← mul_sub]
  rw [geom_sub j,geom_sub (j+1),hd]
  ring

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)

def along (u v x y : Belief) :=
  P.mean * P.ρ.E (fun r => secant (P.j r) u v x y (P.hybrid L x y))

theorem along_ct (hL : ∀ a, Chan (L a) 2) (u v x : Belief) :
    Continuous (P.along L u v x) :=
  continuous_const.mul (Selection.Dist.continuous_E continuous_const fun r =>
    (secant_ct (P.j r) u v x).comp (continuous_id.prodMk
      ((P.hybrid_ct L hL).comp (continuous_const.prodMk continuous_id))))

theorem secant_J (hL : ∀ a, Chan (L a) 2) (u v : Belief)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P.J L (chord fair u v t) - P.J L (chord fair u v s) =
      (t-s) * P.along L u v (chord fair u v s) (chord fair u v t) := by
  rw [P.J_diff L hL,along,mul_left_comm,← P.ρ.left _ (t-s)]
  apply congrArg (P.mean * ·)
  refine P.ρ.eq fun r => secant_eq _ _ _ _ _ _ _ fun i => ?_
  rw [moment_chord u v i ht,moment_chord u v i hs]
  ring

/-- The directional derivative at every point of the segment,
including one-sided derivatives at its two ends. -/
theorem directional_derivative (hL : ∀ a, Chan (L a) 2) (u v : Belief)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun t => P.J L (chord fair u v t))
      (let x := chord fair u v s
       P.mean * P.ρ.E fun r => ∑' i, gradient (P.j r) u v x (P.B L x) i)
      (Set.Icc (0:ℝ) 1) s := by
  let x := chord fair u v s
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h := (P.along_ct L hL u v x).continuousAt.tendsto.comp
    ((chord_ct fair u v s hs).tendsto.mono_left
      (nhdsWithin_mono _ (Set.sdiff_subset (t:={s}))))
  have e : P.along L u v x x = P.mean * P.ρ.E
      (fun r => ∑' i, gradient (P.j r) u v x (P.B L x) i) := by
    rw [along,P.hybrid_diag]
    exact congrArg (P.mean * ·) (P.ρ.eq fun r => (diagonal_series _ _ _ _ _).tsum_eq.symm)
  change Tendsto _ _ (𝓝 (P.mean * P.ρ.E (fun r => ∑' i, gradient (P.j r) u v x (P.B L x) i)))
  rw [← e]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field,P.secant_J L hL u v hs ht.1,mul_div_cancel_left₀ _
    (sub_ne_zero.mpr (show t ≠ s from ht.2))]
  rfl

end Scheme
end Codes.Density
