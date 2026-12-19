module
public import Robustness.ApplyLevel
public import Robustness.Scale
public import RowLP.Selections

@[expose] public section
namespace RowLP.Stability
open MultiView.Many Transfer.Short Finset
noncomputable section

theorem pair_size {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : Transfer.Short.allowance k r ≤ k^r := by
  induction r with
  | zero => simp [Transfer.Short.allowance]
  | succ r ih =>
    rw [Transfer.Short.allowance,pow_succ]
    have hr : 1 ≤ k^r := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_right (k-2) hr
    rw [one_mul,Nat.mul_sub, mul_two] at h
    have := Nat.mul_le_mul_left (k^r) hk
    omega

/-- Proposition 3 in the parameters of (5), using exactly the finite tests from (4). -/
theorem local_loss {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    (a : V) {z : Tuple V I → ℝ} {S : Tables V I} {A : Edge V → ℝ} {N r : ℕ} {α : ℝ}
    (hz : Rows z) (hk : 2 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card I)
    (ha : 0 < α) (ha' : α ≤ 1) (hg : 128 / α ≤ (N:ℝ))
    (hr : (2*(Fintype.card V:ℝ)-1)/(5*α/16) ≤ (r:ℝ))
    (hcut : ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (4+2*α)*Real.log (Fintype.card I) ≤ boundary A B)
    (htest : ∀ U : Finset I, U.card ≤ (Fintype.card V)^r → ∀ f : GridSelection N V U,
      testValue S A (gridCoeff N f) ≤ (U.card:ℝ)*((1+α/8)*Real.log (Fintype.card I))) :
    39/1024*α*Real.log (Fintype.card I)*(distance z (truth a)/2) ≤
      value (weight S) (truth a) - value (weight S) z := by
  have hp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hg
  have hv : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hk
  have hdiv := (div_le_iff₀ (by positivity : 0 < 5*α/16)).mp hr
  have hp' : (0:ℝ) < r := by
    apply lt_of_lt_of_le _ hr
    exact div_pos (by linarith) (by positivity)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card I by exact_mod_cast
    (by omega : 1 ≤ Fintype.card I))
  rw [distance_order a hz, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine deterministic a (A:=A) hz hk ha ha' hl ?_ (N:=N) (by exact_mod_cast hp)
    ?_ (r:=r) (by exact_mod_cast hp') ?_ ?_
  · intro B h₁ h₂
    exact le_trans (le_of_eq (by ring)) (hcut B h₁ h₂)
  · rw [div_le_iff₀ hp]
    linarith [(div_le_iff₀ ha).mp hg]
  · rw [div_le_iff₀ hp']
    linarith
  · intro U hU
    obtain ⟨f,h⟩ := attained_all N S A U
    rw [h]
    exact htest U (hU.trans (pair_size hk r)) f

