module
public import Bethe.ResponseFatou
public import Bethe.GWFactors

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c w a b t W : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}


/-- Probability of a plus spin at the child, given the parent bit.
Here a is the cavity log field from child to parent. -/
def next (c w a : ℝ) (s : Bool) :=
  if s then (1+w)*exp a / ((1+w)*exp a+c) else exp a / (exp a+c+w)

theorem legal (hc : 0 < c) (hw : 0 ≤ w) (a : ℝ) (s : Bool) :
    UnitProb (next c w a s) := by
  unfold next;split <;> constructor
  · positivity
  · rw [div_le_one (by positivity)];linarith
  · positivity
  rw [div_le_one (by positivity)];linarith

theorem gap (hc : 0 < c) (hw : 0 ≤ w) (a : ℝ) :
    next c w a true - next c w a false = dg c w a := by
  simp only [next,ite_true,Bool.false_eq_true,ite_false,dg]
  rw [← mul_div_mul_right _ (gDen c w a) (exp_pos a).ne',gDen_mul]
  field_simp
  ring

theorem normalize (hc : 0 < c) (hw : 0 ≤ w) (a : ℝ) (s : Bool) :
    (∑ j, Bethe.mass (spin c a) j * Bethe.W c w (s,j)) * next c w a s =
      Bethe.mass (spin c a) true * Bethe.W c w (s,true) := by
  cases s <;> simp [Bethe.W,spin,next] <;> field_simp <;> ring

/-- This is exactly the conditional kernel of the maximizing joint belief. -/
theorem conditional {p q d : ℝ} (hc : 0 < c) (hw : 0 ≤ w)
    (h : Fit c w p q d (spin c a)) (s j : Bool) :
    Bethe.mass p s * Bethe.mass (next c w a s) j = Fit.atom c w d (spin c a) (s,j) := by
  have he := Fit.row hc hw h s
  have ht : Bethe.mass p s * next c w a s = Fit.atom c w d (spin c a) (s,true) := by
    rw [← he]
    simp only [Fit.atom,← Finset.sum_div,mul_assoc,← Finset.mul_sum]
    rw [div_mul_eq_mul_div,mul_assoc,normalize hc hw]
  cases j
  · rw [mass_false,mul_sub,mul_one,ht,← he,Fintype.sum_bool]
    ring
  exact ht

theorem edges (hx : T.BP c x u) (hc : 0 < c) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, ∀ s j,
      Bethe.mass (x v) s * Bethe.mass (next c (T.w v i) (T.flip u v i) s) j =
        Fit.atom c (T.w v i) (spin c (u v i)) (spin c (T.flip u v i)) (s,j) := by
  filter_upwards [hx.root,hx.solved.balance] with v hv hb i hi s j
  rw [hv,← hb i hi]
  exact conditional hc (T.hw _ _) (GW.pair_fit hc (T.hw _ _) _ _) s j

end
end Bethe.Tree.Markov
