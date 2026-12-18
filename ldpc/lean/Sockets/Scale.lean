module
public import Sockets.Focus

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {a b d t ε δ h C : ℝ} {n N l : ℕ}

theorem enough (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b ≤ a*n :=
  (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

theorem eventually_positive : ∀ᶠ n : ℕ in atTop, NeZero n :=
  (eventually_gt_atTop 0).mono fun _ hn => NeZero.of_pos hn

theorem ceiling_bounds (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, NeZero l ∧ a*n ≤ (l:ℝ) ∧ (l:ℝ) ≤ 2*a*n := by
  filter_upwards [enough ha 1] with n hn
  have hp : 0 < a*n := by linarith
  exact ⟨_,NeZero.of_pos (Nat.ceil_pos.mpr hp),Nat.le_ceil _,by
    linarith [Nat.ceil_lt_add_one hp.le]⟩

theorem count_ge (h : δ*(n:ℝ) ≤ N) (hn : NeZero n) (hd : 0 < δ) : NeZero N :=
  NeZero.of_pos (Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hd (cast_pos n)).trans_le h))

theorem limit_subsample (hh : 0 < h) {P : ℕ → Prop} (hp : ∀ᶠ n : ℕ in atTop, P n) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, h*n ≤ (N:ℝ) → P N := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp hp
  filter_upwards [enough hh d] with _ hn N hN
  exact hd _ (Nat.cast_le.mp (hn.trans hN))

theorem probes_small (hh : 0 < h) (he : 0 < ε) (hd : 0 ≤ d) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, NeZero l ∧ l ≤ n ∧ ∀ N : ℕ, h*n ≤ (N:ℝ) →
      concentrationError (n*C) d N l ≤ ε := by
  let a := min (1/2) (ε*h/(8*(d+1)))
  have ha : 0 < a := by unfold a;positivity
  have ha' : 2*a ≤ 1 := by linarith [show a ≤ 1/2 from min_le_left _ _]
  have hv : a*(8*(d+1)) ≤ ε*h := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : 8*a*d ≤ ε*h := by linarith
  filter_upwards [eventually_positive,ceiling_bounds ha,
    enough (show 0 < ε^2*a^2 by positivity) (16*C)] with n hn hl hu
  obtain ⟨l,hp,hl,hr⟩ := hl
  have ha2 : l ≤ n := Nat.cast_le.mp (hr.trans (mul_le_of_le_one_left (by positivity) ha'))
  refine ⟨l,hp,ha2,fun N hN => ?_⟩
  have ht := count_ge hN hn hh
  have hs : √(n*C) ≤ ε*(a*n)/4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
  have he1 : 2*√(n*C)/l ≤ ε/2 := by
    rw [div_le_iff₀ (cast_pos l)]
    linarith [mul_le_mul_of_nonneg_left hl he.le]
  have he2 : (l:ℝ)*d/N ≤ ε/4 := by
    rw [div_le_iff₀ (cast_pos N)]
    linarith [mul_le_mul_of_nonneg_right hr hd,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hN he.le]
  unfold concentrationError
  linarith
end
end Sockets

