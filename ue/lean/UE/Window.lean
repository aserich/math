module
public import UE.Rigid

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

def radius (n : ℕ) := log n / √(n:ℝ)

theorem radius_nn (n : ℕ) : 0 ≤ radius n := div_nonneg (log_natCast_nonneg _) (sqrt_nonneg _)

theorem log_size : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp size_top

theorem radius_lim : Tendsto radius atTop (𝓝 0) := by
  simp only [show radius = (fun n : ℕ => log n / √(n:ℝ)) from rfl,Real.sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp size_top

theorem radius_sq (hn : 0 < n) :
    radius n ^ 2 * n = log (n:ℝ) ^ 2 := by
  rw [radius,div_pow,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem radius_cube :
    Tendsto (fun n : ℕ => n * radius n ^ 3) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp size_top
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change log (n:ℝ)^((3:ℕ):ℝ) / (n:ℝ)^((1:ℝ)/2) = _
  rw [← Real.sqrt_eq_rpow,rpow_natCast,radius,div_pow,pow_succ (√(n:ℝ)),sq_sqrt (by positivity)]
  have hs : 0 < √(n:ℝ) := by positivity
  field_simp

theorem radius_scale (q : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, q*n*radius n ^ 3 ≤ ε ∧ exp (q*n*radius n ^ 3) ≤ 1+ε := by
  have ht : Tendsto (fun n : ℕ => q*n*radius n ^ 3) atTop (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using radius_cube.const_mul q
  exact (ht.eventually (ge_mem_nhds he)).and
    (ht.rexp.eventually (ge_mem_nhds (by rw [exp_zero]; linarith)))

theorem window_small (q : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp ((q:ℝ)*log (n+1:ℝ) + q - radius n ^ 2/8*n) ≤ ε := by
  have hh := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp log_size)).eventually
    (ge_mem_nhds he)
  filter_upwards [hh,log_size.eventually (eventually_ge_atTop (8*((q:ℝ)*3+1))),
    eventually_ge_atTop 1] with n hn hl hn'
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hu : log (n+1:ℝ) ≤ log n + 1 := by
    refine (log_le_log (by positivity) (show (n:ℝ)+1 ≤ n*2 by linarith only [hn0])).trans ?_
    rw [log_mul (by positivity) (by positivity)]
    exact add_le_add_right (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) _
  refine le_trans (exp_le_exp.mpr ?_) (show exp (-log n) ≤ ε from hn)
  have he' : (1:ℝ) ≤ log n := by linarith only [hl,Nat.cast_nonneg (α := ℝ) q]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_right hl (log_natCast_nonneg n),radius_sq hn']

end
end UE

