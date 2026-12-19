module
public import Robustness.Level
public import RowLP.Gap

@[expose] public section
namespace RowLP.Stability
open Transfer Short MultiView.Many
open Finset hiding diag
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    (a : V) {z : Tuple V I → ℝ} {S : Tables V I} {A : Edge V → ℝ}
    {N r : ℕ} {L δ κ α ℓ : ℝ}

/-! Application to the LP. Items with repeated object labels have zero charge. -/

omit [Fintype I] in
theorem pair_property (N : ℕ) (S : Tables V I) (A : Edge V → ℝ) :
    Pairs ends (charge N S A) := by
  intro p hp
  have he : p.2.1 ≠ p.2.2 := by
    intro eq
    simp [charge,eq] at hp
  exact card_pair he

theorem use_lower (hz : Rows z) : 2*wrong a z ≤ ∑ i, usage a z i := by
  unfold usage
  rw [sum_comm]
  unfold wrong
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  change 2*moved a z e ≤ _
  by_cases h : moved a z e = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (several a e (active a e h))) (hz.moved_nn a e)

theorem close_gap {G D F B Y Z e : ℝ} (hg : G + Z*(L+δ) ≤ F)
    (hl : B + Y*δ - Z*(L+δ) - Z*e ≤ D) (hs : F - B ≤ κ*Y*L) :
    G-D ≤ Y*(κ*L-δ) + Z*e := by linarith only [hg,hl,hs]

theorem assignment (hz : Rows z) (hk : 2 ≤ Fintype.card V)
    (hL : 0 ≤ L) (hd : 0 ≤ δ) (hs : Signal A L δ) (hn : 0 < N)
    (hr : 0 < r) (hk' : 1/(r:ℝ) ≤ κ)
    (h : Good N S A L (allowance (Fintype.card V) r)) :
    value (weight S) z - value (weight S) (truth a) ≤
      (∑ i, usage a z i)*(κ*L-δ) + wrong a z * ((1/N:ℝ)*L) := by
  let c := fun i => L - fluct N S A i
  have hp : 1 ≤ allowance (Fintype.card V) r := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact le_trans (by omega) (enough hk m)
  have hc : ∀ i, fluct N S A i ≤ L := fun i =>
    sub_nonneg.mp (vertex_nonneg (charge_nn _ _ _) h.budget hp i)
  have hg := total_gain (S:=S) a hz hs hn
  have hl := total_loss a hz hs (add_nonneg hL hd) hn hc
  have ht := Short.transfer (demand a hz) hk (pair_property N S A) (balanced a hz) hr
    (charge_nn N S A) h.budget
  have hh : 0 < (r:ℝ) := by exact_mod_cast hr
  have ka : 0 ≤ κ := (by positivity : 0 ≤ 1/(r:ℝ)).trans hk'
  have hu : (demand a hz).B c ≤ (∑ i, usage a z i)*L := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (fluct_nn N S A i)) ((demand a hz).y_nonneg i)
  have hb : 0 ≤ (demand a hz).B c :=
    sum_nonneg fun i _ => mul_nonneg ((demand a hz).y_nonneg i) (sub_nonneg.mpr (hc i))
  have hs' : (demand a hz).F (charge N S A) - (demand a hz).B c ≤ κ*(∑ i, usage a z i)*L := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu ka)
    apply le_of_mul_le_mul_left _ hh
    have le := mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mp hk') hb
    dsimp [c] at *
    linarith only [ht,le]
  rw [hz.contrast a]
  dsimp [c] at hs'
  exact close_gap hg hl hs'


theorem numerical {D Y Z v : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hl : 0 ≤ ℓ)
    (hv : v ≤ α/128) (hz : 0 ≤ Z) (hy : 2*Z ≤ Y)
    (hd : D ≤ Y*(5*α/16*((1+α/8)*ℓ)-3*α/8*ℓ)+Z*(v*((1+α/8)*ℓ))) :
    39/1024*α*ℓ*Z ≤ -D := by
  have he : (1+α/8)*ℓ ≤ 9/8*ℓ := by nlinarith only [mul_le_mul_of_nonneg_right ha' hl]
  have h1 : 5*α/16*((1+α/8)*ℓ)-3*α/8*ℓ ≤ -(24/1024)*α*ℓ := by
    linarith only [mul_le_mul_of_nonneg_left he ha.le]
  have h2 : v*((1+α/8)*ℓ) ≤ 9/1024*α*ℓ := by
    linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (1+α/8)*ℓ),
      mul_le_mul_of_nonneg_left he ha.le]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Y by linarith only [hy,hz])
  linarith only [hd,h3,mul_le_mul_of_nonneg_left h2 hz,mul_le_mul_of_nonneg_right hy
    (by positivity : 0 ≤ α*ℓ)]

theorem deterministic (hz : Rows z) (hk : 2 ≤ Fintype.card V)
    (ha : 0 < α) (ha' : α ≤ 1) (hl : 0 ≤ ℓ)
    (hs : Signal A ((1+α/8)*ℓ) (3*α/8*ℓ))
    (hn : 0 < N) (hv : 1/(N:ℝ) ≤ α/128)
    (hr : 0 < r) (hk' : 1/(r:ℝ) ≤ 5*α/16)
    (h : Good N S A ((1+α/8)*ℓ) (allowance (Fintype.card V) r)) :
    39/1024*α*ℓ*wrong a z ≤ value (weight S) (truth a) - value (weight S) z := by
  have hnz : 0 ≤ wrong a z := sum_nonneg fun e _ => hz.moved_nn a e
  have he := assignment a hz hk (by positivity) (by positivity) hs hn hr hk' h
  rw [← neg_sub]
  exact numerical ha ha' hl hv hnz (use_lower a hz) he

theorem three_views (hz : Rows z) (hk : Fintype.card V = 3) (hl : 0 ≤ ℓ)
    (hs : Signal A ((1+1/8)*ℓ) (3/8*ℓ))
    (h : Good 128 S A ((1+1/8)*ℓ) 31) :
    39/1024*ℓ*wrong a z ≤ value (weight S) (truth a) - value (weight S) z := by
  have he := deterministic a hz (by omega) zero_lt_one le_rfl hl
    (by simpa only [mul_one] using hs) (N:=128) (by decide)
    (by norm_num) (r:=4) (by decide) (by norm_num)
    (S:=S) (A:=A) (by rw [hk];exact h)
  simpa only [mul_one] using he

end
end RowLP.Stability

