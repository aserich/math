module
public import Bethe.RegularFormula
public import Bethe.OrderIdentity

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


open Channel

theorem minus_only (hc : 0 < c) (hw : 0 ≤ w) :
    K c w 0 0 = log (1+w/c)-log (1+w) := by
  have hf : Fit c w 0 0 0 0 := by
    constructor <;> simp [UnitProb]
  rw [K,Fit.exact_L hc hw hf]
  have he : M c w 0 0 = 1+w/c := by simp [M,same,div_eq_mul_inv]
  rw [he,minus]; simp

theorem all_minus :
    score 4 (1/2) 6 0 = log (169/98) := by
  rw [score,minus_only (by norm_num) (by norm_num),← log_div (by norm_num) (by norm_num)]
  have he : site (1/2) 0 0 = log (1/2) := by simp [site,h]
  rw [he,show (4:ℝ)/2=2 by norm_num,← Nat.cast_ofNat (R:=ℝ) (n:=2),← log_pow,
    ← log_mul (by norm_num) (by norm_num)]
  congr 1;norm_num

theorem pressure_cap {T : Tree} {W : ℝ} (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) (hb : ∀ v, T.b v = 0) : T.bethe c ≤ log (1+c) := by
  rw [Tree.bethe_eq hc hW,Tree.optimum_best hc hW hf]
  apply Tree.best_le hc
  intro x hx
  refine (integral_mono (hx.utility_int hc hW hf) (integrable_const (log (1+c))) ?_).trans_eq
    (by simp)
  intro v
  refine (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun i _ => hx.edge_le hc v i) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  simpa [Tree.vertex,hb] using site_bound hc (T.b v) (hx.unit hc v)

abbrev four := tree 4 (by norm_num : (0:ℝ) ≤ 6)

/-- The unconstrained all-minus belief is a genuine probability vector
and its literal value beats both the pressure and every local rule. -/
theorem constraint :
    UnitProb 0 ∧ ¬Allowed (1/2) 0 ∧
    four.value (1/2) (fun _ => 0) = log (169/98) ∧
    four.bethe (1/2) ≤ log (3/2) ∧
    (∀ y ∈ four.ruleValues (1/2), y ≤ log (3/2)) ∧
    log (3/2) < four.value (1/2) (fun _ => 0) := by
  have he : four.value (1/2) (fun _ => 0) = log (169/98) :=
    (eval 4 _ _ _).trans (by norm_num;exact all_minus)
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hp := pressure_cap hc (bounded 4 (by norm_num : (0:ℝ) ≤ 6))
    (finite _ _) (fun _ => rfl)
  rw [show (1:ℝ)+1/2=3/2 by norm_num] at hp
  refine ⟨by norm_num [UnitProb],by norm_num [Allowed,floorProb],he,hp,?_,?_⟩
  · exact fun y hy => ((Tree.order_lub hc (bounded _ _)).1 hy).trans hp
  rw [he]
  exact log_lt_log (by norm_num) (by norm_num)

end
end Bethe.Regular
