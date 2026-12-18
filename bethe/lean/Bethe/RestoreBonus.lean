module
public import Bethe.Restore

@[expose] public section
namespace Bethe.Tree.Decision
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable (F : (T.cut d).Decision)

def clear (x : T.V × Ω) := F.opened.mass (touched T d) x < 1

theorem clear_root (h : F.clear x) : ¬T.hit d x.1 := by
  intro he
  have hh : touched T d x = 1 := by simp [touched,cost,he]
  have hl : touched T d x ≤ F.opened.mass (touched T d) x := le_add_of_nonneg_right bot_le
  exact h.not_ge (hh.symm.trans_le hl)

theorem clear_move (h : F.clear x) (hi : i ∈ F.opened.ports x) :
    F.clear (T.hop x i) :=
  (F.opened.move_mass (touched T d) hi).trans_lt h

theorem restore_branch (g : T.V × Ω → ℝ≥0∞) (r : ℕ) (i : ℕ) (h : F.clear x) :
    F.restore.opened.branch g r x i = F.opened.branch g r x i := by
  induction r generalizing x i with
  | zero => rfl
  | succ r ih =>
    conv_lhs => erw [branch]
    conv_rhs => erw [branch]
    dsimp only
    erw [F.restore_ports (F.clear_root h)]
    exact congrArg (g x + ·) (sum_congr rfl fun j hj =>
      ih (x:=T.hop x j) _ (F.clear_move h (mem_of_mem_erase hj)))

theorem restore_ball (g : T.V × Ω → ℝ≥0∞) (r : ℕ) (h : F.clear x) :
    F.restore.opened.ballMass g r x = F.opened.ballMass g r x := by
  erw [ballMass,ballMass,star,star,F.restore_ports (F.clear_root h)]
  exact congrArg (g x + ·) (sum_congr rfl fun j hj =>
    F.restore_branch g r (T.back x.1 j) (F.clear_move h hj))

theorem clear_bonus (h : F.clear x) (c : ℝ) (k : ℕ) :
    F.restore.opened.localBonus c k x = F.opened.localBonus c k x := by
  have he : F.restore.opened.count k x = F.opened.count k x := F.restore_ball _ _ h
  have hl : F.restore.opened.load k x = F.opened.load k x := F.restore_ball _ _ h
  simp only [localBonus,he,hl]

theorem restore_bonus (hc : 0 < c) (k : ℕ) (x : T.V × Ω) :
    F.opened.localBonus c k x ≤ F.restore.opened.localBonus c k x +
      log (1+c) * F.opened.av (touched T d) k x := by
  have hn := log_nonneg (show (1:ℝ) ≤ 1+c by linarith)
  have he := mul_nonneg hn (F.opened.av_nonneg (touched T d) k x)
  by_cases hh : F.clear x
  · erw [F.clear_bonus hh c k]
    exact le_add_of_nonneg_right he
  have ht := (F.restore.opened.bonus_bounds hc k x).1
  by_cases hs : F.opened.size x < k
  · refine (F.opened.bonus_bounds hc k x).2.trans (le_add_of_nonneg_of_le ht ?_)
    have hl := (F.opened.mass_small (touched_bound T d) hs).1
    have hh' : 1 ≤ (F.opened.mass (touched T d) x).toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hl (not_lt.mp hh)
    have hlog := (remnant_bounds (x:=(F.opened.fieldSum x).toReal) hc ENNReal.toReal_nonneg).2
    erw [av,ite_eq_left hs,← mul_assoc,mul_comm _ (F.opened.reciprocal x)]
    exact mul_le_mul_of_nonneg_left (hlog.trans (le_mul_of_one_le_right hn hh'))
      (F.opened.reciprocal_unit _).1
  erw [F.opened.bonus_eq c k x,ite_eq_right hs]
  exact add_nonneg ht he

theorem restore_short (hc : 0 < c) (hW : T.Bounded W) (hf : F.finiteScore) (k : ℕ) :
    F.short c k ≤ F.restore.short c k + log (1+c)*T.affected d := by
  have ha := F.opened.av_le (F.finite (T.cut_cap d).finite) (f:=touched T d)
    (mtouched T d) (touched_bound T d) k
  have hb : (∫ x, F.opened.av (touched T d) k x ∂T.seeds.μ) ≤ T.affected d :=
    ha.trans_eq (touched_sum T d)
  have hi : Integrable (F.opened.av (touched T d) k) T.seeds.μ :=
    F.opened.av_int (mtouched T d) (touched_bound T d) k
  have ht := F.restore.returns_int hc hW (F.restore_finite hf) k
  have ha' (x : T.V × Ω) : F.returns c k x ≤ F.restore.returns c k x +
      log (1+c) * F.opened.av (touched T d) k x := by
    unfold returns
    erw [F.restore_star]
    linarith! only [F.restore_bonus hc k x]
  have hm := integral_mono (μ:=T.seeds.μ) (F.returns_int hc (T.cut_bounded hW d) hf k)
    (ht.add (hi.const_mul (log (1+c)))) ha'
  erw [integral_add' ht (hi.const_mul _),integral_const_mul] at hm
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (log_nonneg (le_add_of_nonneg_right hc.le))))

end
end Bethe.Tree.Decision
