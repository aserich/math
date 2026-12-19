-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import BulkStep

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p L N : ℕ} [NeZero N] {B : ℝ} {F : Table κ p}

theorem exchange_bound (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (u : Kind L → ℝ) (d : ℝ≥0) (j : Fin (p+1)) (v : control L p) :
    |cavity N d F u (Cavity.fresh F j v) - cavity N d F u (veteran F j v)| ≤
      exchangeError B d p N := by
  let s := scoreRate N
  let r := reservoirRate d p N
  let t := intensity p d
  have hn := gain_int (N := N) u F (Q := Cavity.fresh F j v) (B := B) (fun _ => changed_fits hf j v) r t s
  have ho := gain_int (N := N) u F (Q := veteran F j v) (B := B) (fun _ => old_fits hf j v) r t s
  obtain ⟨hi,hm⟩ := census L N s
  have h := (hi.div_const (N:ℝ)).const_mul 2
  have hg (z : Points L N) :
      ‖newGain d F (decorate u z) j v - oldGain d F (decorate u z) j v‖ ≤
        2*((z.1:ℝ)/N) + 2 * newError B d p N := by
    rw [Real.norm_eq_abs]
    exact gain_row u _ _ hb hf hs v j d
  have hh := norm_integral_le_of_norm_le (h.add (integrable_const (2 * newError B d p N)))
    (ae_of_all _ hg)
  simp only [Pi.add_apply] at hh
  rw [Real.norm_eq_abs,integral_add h (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_div,hm] at hh
  unfold cavity weighted
  rw [← integral_sub hn ho]
  exact hh

#print axioms step_bound
#print axioms exchange_bound

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
