module
public import UE.Tariff

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

theorem mini_log (_ha : 0 ≤ a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, (m:ℝ) ≤ a*n → log ((m:ℝ)+1) ≤ ε*n := by
  filter_upwards [(sqrt_ratio (a+1)).eventually (gt_mem_nhds (half_pos he)),
    eventually_ge_atTop 1] with n hn hn'
  intro m hm
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hl := log_le_sub_one_of_pos (show 0 < √((m:ℝ)+1) by positivity)
  rw [log_sqrt (by positivity)] at hl
  have hh : (m:ℝ)+1 ≤ (a+1)*n := by linarith only [hm,hn0]
  have hp := (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hn0)).mp hn
  linarith only [hp,hl,Real.sqrt_le_sqrt hh]

theorem tariff_small (A : Type) [Fintype A] (d : Market k) (ha : 0 ≤ a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, (m:ℝ) ≤ a*n → tariff A d n m ≤ ε*n := by
  let q := (Fintype.card A:ℝ)
  let h := (Fintype.card d.Color:ℝ)
  let u := ε/2/(1+q+2*h*q)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [mini_log zero_le_one hu, mini_log (mul_nonneg ha
    (Nat.cast_nonneg (α := ℝ) k)) hu,
    (size_top.const_mul_atTop (half_pos he)).eventually (eventually_ge_atTop (q+h*q*2))]
    with n hn hm hv
  intro m hl
  have hu' : u*(1+q+2*h*q) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hd := hn (m := n) (by simp)
  have hx := hm (m := m*k) (by
    rw [Nat.cast_mul,mul_right_comm a]
    exact mul_le_mul_of_nonneg_right hl (by positivity))
  change q+h*(q*(2+log (((m*k:ℕ):ℝ)+1)))+
    (q*log ((n:ℝ)+1)+h*q*log (((m*k:ℕ):ℝ)+1)) ≤ ε*n
  linarith only [mul_le_mul_of_nonneg_left hd hq,
    mul_le_mul_of_nonneg_left hx (mul_nonneg hh hq),hv,
    mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) n),congrArg (· * (n:ℝ)) hu']

theorem exp_dies (ha : 0 < a) : Tendsto (fun n : ℕ => exp (-(a*n))) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (size_top.const_mul_atTop ha))

theorem exp_small (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-(a*n)) ≤ ε := (exp_dies ha).eventually (ge_mem_nhds he)

end
end UE

