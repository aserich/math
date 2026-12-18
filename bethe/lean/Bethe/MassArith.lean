module
public import Bethe.BoostBest

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {T : Tree} {D E : T.Mask} {f g : T.V → ℝ≥0∞}
    {v : T.V} {i k : ℕ} {a c δ : ℝ}

theorem branch_ne_top (h : ∀ v, f v ≠ ∞) (r : ℕ) (v : T.V) (i : ℕ) :
    T.branch f r v i ≠ ∞ := by
  induction r generalizing v i with
  | zero => exact ENNReal.zero_ne_top
  | succ r ih =>
    rw [branch]
    exact ENNReal.add_ne_top.mpr ⟨h _,ENNReal.sum_ne_top.mpr (fun _ _ => ih _ _)⟩

theorem ball_ne_top (h : ∀ v, f v ≠ ∞) (r : ℕ) (v : T.V) :
    T.ballMass f r v ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨h _,ENNReal.sum_ne_top.mpr (fun _ _ => branch_ne_top h _ _ _)⟩

theorem count_fin (T : Tree) (r : ℕ) (v : T.V) : T.count r v ≠ ∞ :=
  ball_ne_top (T:=T) (fun _ => ENNReal.one_ne_top) _ _

theorem count_pos (T : Tree) (r : ℕ) (v : T.V) : 0 < (T.count r v).toReal := by
  have hh : 1 ≤ T.count r v := le_add_of_nonneg_right bot_le
  exact ENNReal.toReal_pos (zero_lt_one.trans_le hh).ne' (T.count_fin _ _)

theorem load_fin (T : Tree) (r : ℕ) (v : T.V) : T.load r v ≠ ∞ :=
  ball_ne_top (T:=T) (fun _ => ENNReal.ofReal_ne_top) _ _

theorem ball_linear (T : Tree) (f g : T.V → ℝ≥0∞) (r : ℕ) (v : T.V) (x : ℝ≥0∞) :
    T.ballMass (fun v => f v + x*g v) r v =
      T.ballMass f r v + x * T.ballMass g r v := by
  have hh (n : ℕ) (v : T.V) (i : ℕ) : T.branch (fun v => f v + x*g v) n v i =
      T.branch f n v i + x * T.branch g n v i := by
    induction n generalizing v i with
    | zero => simp [branch]
    | succ n ih =>
      rw [branch]
      conv_rhs => rw [branch,branch]
      simp only [flip,ih,sum_add_distrib,mul_add,mul_sum]
      ac_rfl
  simp only [ballMass,star,flip,hh,sum_add_distrib,mul_add,mul_sum]
  ac_rfl

theorem Mask.ball_le (h : ∀ v, ∀ i ∈ T.ports v, D.use v i → E.use v i)
    (hfg : f ≤ g) (k : ℕ) (v : T.V) :
    D.tree.ballMass f k v ≤ E.tree.ballMass g k v := by
  have hp (v : T.V) : D.tree.ports v ⊆ E.tree.ports v :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h v i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩
  have hh (n : ℕ) (v : T.V) (i : ℕ) : D.tree.branch f n v i ≤ E.tree.branch g n v i := by
    induction n generalizing v i with
    | zero => exact le_rfl
    | succ n ih =>
      conv_lhs => erw [branch]
      conv_rhs => erw [branch]
      exact add_le_add (hfg v) ((sum_le_sum (fun j _ => ih (T.move v j) (T.back v j))).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (hp v)) fun _ _ _ => bot_le))
  exact add_le_add (hfg v) ((sum_le_sum (fun j _ => hh k (T.move v j) (T.back v j))).trans
    (sum_le_sum_of_subset_of_nonneg (hp v) fun _ _ _ => bot_le))

theorem bonus_mono {S : Tree} {u : S.V} (hc : 0 < c)
    (h₁ : T.count k v ≤ S.count k u) (h₂ : T.load k v ≤ S.load k u) :
    S.localBonus c k u ≤ T.localBonus c k v := by
  by_cases hs : S.count k u < k
  · rw [localBonus,localBonus,ite_eq_left hs,ite_eq_left (h₁.trans_lt hs)]
    exact mul_le_mul (inv_anti₀ (T.count_pos _ _) (ENNReal.toReal_mono (S.count_fin _ _) h₁))
      (remnant_anti hc (ENNReal.toReal_mono (S.load_fin _ _) h₂))
      (remnant_bounds hc ENNReal.toReal_nonneg).1 (by positivity)
  rw [localBonus,ite_eq_right hs]
  exact (T.bonus_bounds hc _ _).1

theorem Mask.bonus_le (h : ∀ v, ∀ i ∈ T.ports v, D.use v i → E.use v i)
    (hc : 0 < c) (k : ℕ) (v : T.V) :
    E.tree.localBonus c k v ≤ D.tree.localBonus c k v :=
  bonus_mono hc (Mask.ball_le h le_rfl k v) (Mask.ball_le h le_rfl k v)

theorem remnant_drop {x y : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hxy : y ≤ x+δ) :
    remnant c x ≤ remnant c y + δ := by
  have hh := log_le_log (add_pos (exp_pos x) hc)
    (add_le_add (exp_le_exp.mpr (show x ≤ x+δ by linarith)) (le_refl c))
  rw [log_add_exp _ hc,log_add_exp _ hc] at hh
  have ht := remnant_anti hc hxy
  unfold remnant at *
  linarith only [hh,ht]

theorem bonus_shift {S : Tree} {u : S.V} (hc : 0 < c) (hδ : 0 ≤ δ)
    (he : T.count k v = S.count k u)
    (h : S.load k u ≤ T.load k v + ENNReal.ofReal δ*T.count k v) :
    T.localBonus c k v ≤ S.localBonus c k u + δ := by
  rw [localBonus,localBonus,← he]
  split
  next =>
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨T.load_fin k v,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (T.count_fin _ _)⟩) h
    rw [ENNReal.toReal_add (T.load_fin k v)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (T.count_fin _ _)),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ] at hh
    have hc' := T.count_pos k v
    have hi := remnant_drop hc (mul_nonneg hδ hc'.le) hh
    rw [← div_eq_inv_mul,← div_eq_inv_mul,div_le_iff₀ hc',add_mul,div_mul_cancel₀ _ hc'.ne']
    exact hi
  exact le_add_of_nonneg_right hδ

end
end Bethe.Tree
