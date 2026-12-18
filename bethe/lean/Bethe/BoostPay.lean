module
public import Bethe.MassArith

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W δ ε a L : ℝ} {d r s k i : ℕ} {P : Paint} {Q : Palette} {T : Tree}
    {x : T.V → ℝ} (R : Boost W δ)


variable {p w y : ℝ}

@[simp] theorem reward_zero (y : ℝ) : reward y 0 = -log (1+y) := by
  simp [reward,h]

theorem log_offset (hδ : 0 ≤ δ) (hx : 0 ≤ w) (h : y ≤ w+δ) (hy : 0 ≤ y) :
    log (1+y) ≤ log (1+w) + δ := by
  rw [← sub_le_iff_le_add',← log_div (by positivity) (by positivity)]
  have he := log_le_sub_one_of_pos (show 0 < (1+y)/(1+w) by positivity)
  refine he.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  nlinarith

theorem reward_up (hδ : 0 ≤ δ) (hw : 0 ≤ w) (hy : w ≤ y) (hd : y ≤ w+δ)
    (hp : UnitProb p) (hz : w = 0 → p = 0) : reward w p ≤ reward y p + δ := by
  have he := log_offset hδ hw hd (hw.trans hy)
  rcases hw.eq_or_lt with h|h
  · rw [hz h.symm,reward_zero,reward_zero];linarith
  have hh := mul_le_mul_of_nonneg_left (log_le_log h hy) hp.1
  unfold reward;linarith

theorem reward_down (ha : 0 < a) (hw : 0 ≤ w) (hy : w ≤ y)
    (hd : y ≤ w+a*a) (h : 0 < y) (hp : UnitProb p) :
    reward y p ≤ reward w (if w < a then 0 else p) + a := by
  split
  next hl =>
    rw [reward_zero]
    linarith only [reward_le hp h,log_le_sub_one_of_pos (show 0 < 1+w by positivity),hl]
  next hl =>
    have hw' : 0 < w := ha.trans_le (not_lt.mp hl)
    have hh := log_le_log (show 0 < 1+w by positivity) (add_le_add le_rfl hy)
    have he : log y - log w ≤ a := by
      rw [← log_div h.ne' hw'.ne']
      refine (log_le_sub_one_of_pos (div_pos h hw')).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ hw']
      nlinarith
    have hg := mul_le_mul_of_nonneg_left he hp.1
    have hb := mul_le_of_le_one_left ha.le hp.2
    unfold reward
    linarith only [hb,hg,hh]

def edgeBound (W a : ℝ) := |log a| + |log W| + W

theorem edgeBound_nn (hW : 0 ≤ W) (a : ℝ) : 0 ≤ edgeBound W a :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hW

theorem reward_cut_bound (ha : 0 < a) (hw : 0 ≤ w) (hW : w ≤ W) (hp : UnitProb p) :
    |reward w (if w < a then 0 else p)| ≤ edgeBound W a := by
  split
  next hl =>
    rw [reward_zero,abs_neg,abs_of_nonneg (log_nonneg (le_add_of_nonneg_right hw))]
    unfold edgeBound
    linarith only [hW,log_le_sub_one_of_pos (show 0 < 1+w by positivity),
      abs_nonneg (log a),abs_nonneg (log W)]
  next hl =>
    have hh := ha.trans_le (not_lt.mp hl)
    refine reward_abs hp hh ?_ hW
    have hl' := log_le_log ha (not_lt.mp hl)
    have hr := log_le_log hh hW
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log W),neg_le_abs (log a),abs_nonneg (log a),abs_nonneg (log W)]

theorem add_edge_error (hd : T.Cap d) (ha : 0 ≤ a) (v : T.V)
    {f g : T.V → ℕ → ℝ} (h : ∀ i ∈ T.ports v, f v i ≤ g v i + a) :
    T.star f v ≤ T.star g v + d*a := by
  have h₀ := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₀
  exact h₀.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd v)) ha))

namespace Tree
open Labels

def unboost (E : (T.boost R).seeds.Mask) : T.seeds.Mask :=
  ⟨E.use,E.test,E.rev⟩

theorem ball_unboost (E : (T.boost R).seeds.Mask) (f : T.seeds.V → ℝ≥0∞)
    (k : ℕ) (v : T.seeds.V) :
    E.tree.ballMass f k v = (unboost R E).tree.ballMass f k v := by
  have hh (n : ℕ) (v : T.seeds.V) (i : ℕ) :
      E.tree.branch f n v i = (unboost R E).tree.branch f n v i := by
    induction n generalizing v i with
    | zero => rfl
    | succ n ih =>
      conv_lhs => erw [branch]
      conv_rhs => erw [branch]
      exact congrArg (f v + ·) (sum_congr rfl fun j _ =>
        ih (T.seeds.move v j) (T.seeds.back v j))
  exact congrArg (f v + ·) (sum_congr rfl fun j _ =>
    hh k (T.seeds.move v j) (T.seeds.back v j))

theorem bonus_boost (hc : 0 < c) (hW : T.Bounded W) (hδ : 0 < δ)
    {D : T.seeds.Mask} {E : (T.boost R).seeds.Mask}
    (h : ∀ v, ∀ i ∈ T.seeds.ports v, D.use v i ↔ E.use v i)
    (k : ℕ) (v : T.seeds.V) :
    D.tree.localBonus c k v ≤ E.tree.localBonus c k v + δ := by
  have hh : ∀ v, ∀ i ∈ T.seeds.ports v, D.use v i ↔ (unboost R E).use v i := h
  rw [Mask.bonus_congr hh]
  let Z := (unboost R E).tree
  refine bonus_shift hc hδ.le (ball_unboost R E (fun _ => 1) k v).symm ?_
  unfold load
  erw [ball_unboost R E]
  change Z.ballMass (fun x => ENNReal.ofReal (R.f (T.b x.1))) k v ≤
    Z.ballMass (fun x => ENNReal.ofReal (T.b x.1)) k v + ENNReal.ofReal δ * Z.ballMass (fun _ => 1) k v
  erw [← Z.ball_linear]
  refine Mask.ball_le (D:=unboost R E) (E:=unboost R E)
    (fun _ _ _ a => a) ?_ k v
  intro x
  dsimp only
  rw [mul_one,← ENNReal.ofReal_add (T.hb _) hδ.le]
  exact ENNReal.ofReal_le_ofReal (R.close _ ⟨T.hb _,hW.2.1 _⟩).2.le

theorem bonus_unboost (hc : 0 < c) (hW : T.Bounded W)
    {D : T.seeds.Mask} {E : (T.boost R).seeds.Mask}
    (h : ∀ v, ∀ i ∈ T.seeds.ports v, D.use v i → E.use v i)
    (k : ℕ) (v : T.seeds.V) :
    E.tree.localBonus c k v ≤ D.tree.localBonus c k v := by
  have hh : ∀ v, ∀ i ∈ T.seeds.ports v, D.use v i → (unboost R E).use v i := h
  refine bonus_mono hc ((Mask.ball_le hh (le_refl (fun _ => 1)) k v).trans_eq
    (ball_unboost R E _ k v).symm) ?_
  unfold load
  erw [ball_unboost R E]
  exact Mask.ball_le hh (f:=fun x : T.V × Ω => ENNReal.ofReal (T.b x.1))
    (g:=fun x : T.V × Ω => ENNReal.ofReal (R.f (T.b x.1))) (fun _ =>
      ENNReal.ofReal_le_ofReal (R.close _ ⟨T.hb _,hW.2.1 _⟩).1) k v

end Tree
end
end Bethe
