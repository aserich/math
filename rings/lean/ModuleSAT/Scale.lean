module
public import ModuleSAT.Contact

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}

def Density (M : ℕ → ℕ) (t : ℝ) :=
  Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 t)

theorem Density.nonneg (h : Density M t) : 0 ≤ t :=
  ge_of_tendsto h (Eventually.of_forall fun _ => by positivity)

theorem Density.next (h : Density M t) :
    Tendsto (fun n => (M n:ℝ) / (n+1:ℝ)) atTop (𝓝 t) := by
  have he := (show Tendsto _ _ _ from h).mul (tendsto_natCast_div_add_atTop (1:ℝ))
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

theorem Density.grows (h : Density M t) (ht : 0 < t) :
    Tendsto M atTop atTop := by
  have hh : ∀ᶠ n in atTop, t/2 * n ≤ (M n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0,tendsto_order.mp h |>.1 (t/2) (by linarith)] with n hn he
    exact (le_div_iff₀ (by positivity)).mp he.le
  exact tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono' _ hh (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)))

def countAt (t : ℝ) (n : ℕ) := ⌊t * n⌋₊

theorem count_density (ht : 0 ≤ t) : Density (countAt t) t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [Density,countAt]
  have he := (tendsto_nat_floor_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ht)).mul_const t
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,countAt]
  field_simp

theorem ratios {f g : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / n) atTop (𝓝 a))
    (hg : Tendsto (fun n => g n / n) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n => f n / g n) atTop (𝓝 (a/b)) := by
  refine (hf.div hg hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show (n:ℝ) ≠ 0 by positivity)]

theorem density_plus_one (h : Density M t) :
    Tendsto (fun n => ((M n:ℝ)+1) / n) atTop (𝓝 t) := by
  have hh := (show Tendsto _ _ _ from h).add
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  simpa only [add_zero,← add_div] using hh

theorem sublinear_sqrt {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / n) atTop (𝓝 a)) :
    Tendsto (fun n => √(f n) / n) atTop (𝓝 0) := by
  have he := (hf.div_atTop tendsto_natCast_atTop_atTop).sqrt
  rw [Real.sqrt_zero] at he
  refine he.congr' (Eventually.of_forall ?_)
  intro n
  rw [div_div,Real.sqrt_div' _ (by positivity),Real.sqrt_mul_self (by positivity)]

theorem best_density (w : Marks G F k) (h : Density M t) :
    Tendsto (fun n => best w ((M n:ℝ)/n) 0) atTop (𝓝 (best w t 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd := (((show Tendsto _ _ _ from h).sub_const t).abs).mul_const (log (Nat.card F))
  rw [sub_self,abs_zero,zero_mul] at hd
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
  rw [Real.norm_eq_abs,abs_le]
  have hh : (0:ℝ) ≤ M n / (n:ℝ) := by positivity
  have he := best_close w (x := 0) le_rfl hh h.nonneg
  rw [abs_sub_comm] at he
  constructor <;> linarith [best_close w (x := 0) le_rfl h.nonneg hh]

end
end ModuleSAT

