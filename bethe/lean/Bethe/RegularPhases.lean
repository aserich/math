module
public import Bethe.RegularFormula
public import Bethe.Extinction

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


variable {T : Tree} {n : ℕ}

theorem floor (hc : 0 < c) (hw : 0 ≤ w) (n : ℕ) :
    (tree n hw).B₀ c + n/2 * log (1+w) = phi n c w 0 := by
  rw [← Tree.floor_value hc (bounded n hw) (finite n hw) (fun _ => rfl),eval]
  simpa only [mul_zero,spin_zero] using phi_fixed hc hw (defect_zero n c w)

/-- Exact regular phase test, in the pressure normalization of the paper. -/
theorem transition (hn : 3 ≤ n) (hc : 1 < c) (hw : 0 ≤ w) :
    ((tree n hw).bethe c = (tree n hw).B₀ c ↔ w ≤ critical n c) ∧
    ((tree n hw).B₀ c < (tree n hw).bethe c ↔ critical n c < w) := by
  have hd : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n from hn)
  have he := normalized (n:=n) (by omega) (by linarith : 0 < c) hw
  have hf := floor (by linarith : 0 < c) hw n
  rcases le_or_gt w (critical n c) with h|h
  · have hh := below_value_eq hd hc hw h
    exact ⟨iff_of_true (by linarith) h,iff_of_false (by linarith) h.not_gt⟩
  have hh := above_value hd hc h
  exact ⟨iff_of_false (by linarith) h.not_ge,iff_of_true (by linarith) h⟩

/-- Extend across negative arguments solely to use ordinary real derivatives. -/
def pressure (n : ℕ) (c w : ℝ) :=
  (tree n (le_max_left 0 w)).bethe c + n/2 * log (1+max 0 w)

theorem pressure_eq (n : ℕ) (c : ℝ) (hw : 0 ≤ w) :
    pressure n c w = (tree n hw).bethe c + n/2*log (1+w) := by
  unfold pressure
  simp only [max_eq_right hw]

theorem pressure_jump (hn : 3 ≤ n) (hc : 1 < c) :
    derivWithin (pressure n c) (Set.Iic (critical n c)) (critical n c) <
    derivWithin (pressure n c) (Set.Ici (critical n c)) (critical n c) := by
  have hd : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n from hn)
  have he : pressure n c =ᶠ[𝓝 (critical n c)] value n c := by
    filter_upwards [lt_mem_nhds (critical_pos hd hc)] with t ht
    rw [pressure_eq n c ht.le,normalized (by omega) (by linarith : 0 < c)]
  rw [he.derivWithin_eq_of_nhds,he.derivWithin_eq_of_nhds]
  exact first_order hd hc

theorem separation (hn : 3 ≤ n) (hc : 1 < c) :
    0 < critical n c ∧ critical n c < linear n c ∧
    (n-1 : ℝ)*theta c (critical n c) < 1 ∧ (n-1 : ℝ)*theta c (linear n c) = 1 := by
  have hd : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n from hn)
  have hk := critical_pos hd hc
  have hl := sublinear hd hc
  have hw := hk.trans hl
  have hs := (lt_div_iff₀ (by linarith : 0 < (n:ℝ)-2)).mp hl
  have ht : linear n c * ((n:ℝ)-2) = 1+c := div_mul_cancel₀ _ (by linarith)
  refine ⟨hk,hl,?_,?_⟩
  · rw [theta,← mul_div_assoc,div_lt_iff₀ (by linarith)]
    linarith
  rw [theta,← mul_div_assoc,div_eq_iff (by linarith)]
  linarith

end
end Bethe.Regular
