module
public import UE.PairWitness

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Cycle
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


instance extFinite : Fintype (Extensions n) := by unfold Extensions; infer_instance

omit [DecidableEq V] in
theorem pair_count (hv : Fintype.card V = n+2) :
    (Fintype.card (Pair V):ℝ) = ((n:ℝ)+1)*(n+2) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,hv,Nat.descFactorial_succ,
    Nat.descFactorial_succ,Nat.descFactorial_zero]
  simp

omit [DecidableEq V] in
theorem slots_count [Nonempty V] (F : Table V m 3 → Prop) [DecidablePred F] :
    chance (draw V 3 m) F = (Fintype.card {x // F x}:ℝ)/((Fintype.card V:ℝ)^3)^m := by
  rw [chance, draw, iid_uniform,iid_uniform,Dist.uniform_E]
  congr 1
  · simp [mask_def,Fintype.card_subtype]
  simp [Config]

theorem ext_count :
    (Fintype.card (Residual n):ℝ) * (width*n)^2 ≤ (Fintype.card (Extensions n):ℝ) := by
  unfold Extensions
  rw [Fintype.card_sigma, Nat.cast_sum]
  conv_lhs => rw [← card_univ (α := Residual n), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro Y _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  exact pow_le_pow_left₀ (mul_nonneg width_pos.le (Nat.cast_nonneg _)) Y.2.2.choose_spec.2.2 2

theorem residual_count :
    ∀ᶠ n : ℕ in atTop, mass * ((n:ℝ)^3)^n ≤ (Fintype.card (Residual n):ℝ) := by
  filter_upwards [residual_probability,eventually_gt_atTop 0] with n hh hn
  have : NeZero n := ⟨hn.ne'⟩
  have h := hh (V:=Fin n) (Fintype.card_fin _)
  rw [slots_count, Fintype.card_fin,le_div_iff₀ (by positivity)] at h
  exact h

theorem preserve_mass (hn : 0 < n) :
    exp (-6) * (((n:ℝ)+2)^3)^n ≤ ((n:ℝ)^3)^n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb : (n:ℝ)+2 ≤ exp (2/n) * n := by
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (2/n)) hn'.le
    rw [add_mul,div_mul_cancel₀ _ hn'.ne',one_mul] at hu
    linarith
  have h := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb 3) n
  apply le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [mul_pow,mul_pow,← mul_assoc, ← exp_nat_mul, ← exp_nat_mul,← exp_add]
  rw [show -6+(n:ℝ)*(↑(3:ℕ)*(2/n)) = 0 by push_cast; field_simp; ring,exp_zero,one_mul]

def unitCost := mass * exp (-6) * width^2 / 8

theorem unitCost_pos : 0 < unitCost := by
  have := mass_pos
  have := width_pos
  unfold unitCost
  positivity

theorem pair_fraction (hn : 2 ≤ n) :
    unitCost / ((n:ℝ)+2)^2 * (((n:ℝ)+2)^3)^(n+2) ≤
      ((n:ℝ)+1)*(n+2) * (mass*((n:ℝ)^3)^n * (width*n)^2) := by
  have hp := mass_pos
  have ht := width_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (preserve_mass (by omega : 0 < n)) hp.le)
    (sq_nonneg _)) (by positivity))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (((n:ℝ)+2)/2)^2 ≤ (n:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : ((n:ℝ)+2)/2 ≤ n+1 := by linarith
  have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_right h3
    (show (0:ℝ) ≤ (n+2:ℝ) * mass * exp (-6) * width^2 * (((n:ℝ)+2)^3)^n by positivity)
  convert hc using 1
  · unfold unitCost
    rw [pow_add]
    field_simp
    ring
  ring

theorem witness_lower : ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V], Fintype.card V = n+2 →
      ∀ I : Positions n, unitCost / ((n:ℝ)+2)^2 ≤ chance (draw V 3 (n+2)) (witness I) := by
  filter_upwards [residual_count, eventually_ge_atTop 2] with n hc hn
  intro V _ _ _ hv I
  have h := Fintype.card_le_of_injective _ (injective_witness hv I)
  rw [Fintype.card_prod] at h
  rw [slots_count, hv,Nat.cast_add,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  have hp := mass_pos
  refine le_trans (pair_fraction hn) (le_trans ?_ (Nat.cast_le.mpr h))
  rw [Nat.cast_mul,pair_count hv]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ext_count) (by positivity)

end Cycle

