module
public import Bethe.MarkovTransition
public import Bethe.GWProduct
public import Bethe.GWDrift

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

variable {p q : ℝ}


abbrev law := copies (List ℕ) unitLaw

def draw (p z : ℝ) : Bool := if z ≤ p then true else false
def bit (s : Bool) : ℝ := if s then 1 else 0

theorem bit_unit (s : Bool) : UnitProb (bit s) := by
  cases s <;> simp [UnitProb,bit]

theorem draw_mean (hp : UnitProb p) (f : Bool → ℝ) :
    (∫ z, f (draw p z) ∂unitLaw) = p * f true + (1-p)*f false := by
  have he : (fun z => f (draw p z)) = (Set.Iic p).piecewise (fun _ => f true)
      (fun _ => f false) := by
    funext z; by_cases h : z ≤ p <;> simp [Set.piecewise,draw,h]
  rw [he,integral_piecewise measurableSet_Iic (integrable_const _).integrableOn
    (integrable_const _).integrableOn,setIntegral_const,setIntegral_const,measureReal_compl
    measurableSet_Iic,probReal_univ,cdf hp,smul_eq_mul,smul_eq_mul]

theorem draw_step (hp : UnitProb p) (i : ℕ) (f : Bool → Orchard ℝ → ℝ)
    (hm : ∀ s, Measurable (f s)) (hb : ∀ s z, UnitProb (f s z)) :
    (∫ z, f (draw p (z [])) (Orchard.child z i) ∂law) =
      p * (∫ z, f true z ∂law) + (1-p) * (∫ z, f false z ∂law) := by
  let g (z : ℝ × Orchard ℝ) := f (draw p z.1) z.2
  have hg : Measurable g := by
    have hh : g = fun z => if z.1 ≤ p then f true z.2 else f false z.2 := by
      funext z; simp only [g,draw]; split <;> rfl
    rw [hh]
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      ((hm _).comp measurable_snd) ((hm _).comp measurable_snd)
  have hi : Integrable g (unitLaw.prod law) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable <| Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g z from (hb _ _).1)]
      exact (hb _ _).2
  have he := GW.split unitLaw ([] : List ℕ) (g:=List.cons i) (fun l => List.cons_ne_nil i l)
    (fun _ _ h => (List.cons.inj h).2)
  exact (GW.expectation he hg).trans <| (integral_prod g hi).trans <|
    draw_mean hp (fun s => ∫ z, f s z ∂law)

end
end Bethe.Tree.Markov
