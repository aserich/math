module
public import Bethe.Clearance

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {v : T.V} {u : S.V} {a b : Option ℕ}
  {R R' : ℝ → ℝ → Prop} {P : Paint} {r k : ℕ} {W δ ε : ℝ}

variable {A : Finset ℝ} {a₁ a₂ : ℝ}

theorem Alike.space_le (h : Alike (fun x y => |x-y| < δ) r v u) (hδ : 0 < δ) :
    space A T r v - δ ≤ space A S r u := by
  induction r generalizing v u with
  | zero => exact margin_move hδ h.1
  | succ r ih =>
    obtain ⟨h,e,he⟩ := h
    rw [space,space]
    have hp := (le_fold_min (space A T (r+1) v)).mp (le_refl (space A T (r+1) v))
    refine (le_fold_min _).mpr ⟨(sub_le_sub hp.1 le_rfl).trans (ih h),?_⟩
    intro j hj
    let i := e.symm ⟨j,hj⟩
    have hh := he i
    have hij : e i = ⟨j,hj⟩ := e.apply_symm_apply _
    rw [hij] at hh
    have ha := le_min_iff.mp (hp.2 i.val i.property)
    exact le_min ((sub_le_sub ha.1 le_rfl).trans (margin_move hδ hh.1))
      ((sub_le_sub ha.2 le_rfl).trans (ih hh.2))

theorem Alike.space_code (h : Alike (fun x y => |x-y| < δ) r v u)
    (hδ : δ < space A T r v) :
    T.code (thresholds A) r v = S.code (thresholds A) r u := by
  induction r generalizing v u with
  | zero =>
    exact congrArg number (Prod.ext (margin_color (A:=A) h.1 hδ) h.2)
  | succ r ih =>
    obtain ⟨h,e,he⟩ := h
    rw [space,lt_fold_min] at hδ
    refine code_step.mpr ⟨ih h hδ.1,e,fun i => ?_⟩
    obtain ⟨hw,hh⟩ := lt_min_iff.mp (hδ.2 i.val i.property)
    exact ⟨margin_color (he i).1 hw,ih (he i).2 hh⟩

/-- Cut off a test near all discontinuities of the paint, including
those of marks on incident edges. -/
def cutoff (A : Finset ℝ) (r n : ℕ) (T : Tree) (v : T.V) := min 1 (n * space A T r v)

theorem cutoff_unit (A : Finset ℝ) (r n : ℕ) (v : T.V) : UnitProb (cutoff A r n T v) :=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (space_nn _ _ _ _)),min_le_left _ _⟩

theorem cutoff_le (n : ℕ) (hδ : 0 < δ) (h : Close (r+1) δ v u) :
    cutoff A r n T v - n*δ ≤ cutoff A r n S u := by
  refine le_min ((sub_le_self _ (by positivity)).trans (cutoff_unit A r n v).2) ?_
  exact (sub_le_sub (min_le_right _ _) le_rfl).trans (by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.alike.space_le hδ) (Nat.cast_nonneg n))

theorem cutoff_close (n : ℕ) (hδ : 0 < δ) (h : Close (r+1) δ v u) :
    |cutoff A r n T v-cutoff A r n S u| ≤ n*δ :=
  abs_le.mpr ⟨by linarith only [cutoff_le (A:=A) n hδ h.symm],
    by linarith only [cutoff_le (A:=A) n hδ h]⟩

def smooth (A : Finset ℝ) (r n : ℕ) (f : ℕ → ℝ) (T : Tree) (v : T.V) :=
  cutoff A r n T v * f (T.code (thresholds A) r v)

theorem smooth_close (n : ℕ) (hδ : 0 < δ) (h : Close (r+1) δ v u)
    {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    |smooth A r n f T v - smooth A r n f S u| ≤ (2*n)*δ := by
  unfold smooth
  by_cases he : T.code (thresholds A) r v = S.code (thresholds A) r u
  · rw [he,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans
      ((cutoff_close n hδ h).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hp {J K : Tree} {a : J.V} {b : K.V} (h : Close (r+1) δ a b)
      (he : J.code (thresholds A) r a ≠ K.code (thresholds A) r b) (i : ℕ) :
      |cutoff A r n J a * f i| ≤ n*δ := by
    rw [abs_mul,abs_of_nonneg (cutoff_unit _ _ _ _).1]
    refine (mul_le_of_le_one_right (cutoff_unit _ _ _ _).1 (hf i)).trans ?_
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (le_of_not_gt (fun e => he (h.alike.space_code e))) (Nat.cast_nonneg _))
  refine (abs_sub _ _).trans ((add_le_add (hp h he _) (hp h.symm (Ne.symm he) _)).trans_eq ?_)
  ring

end
end Bethe.Tree.Ball
