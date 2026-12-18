module
public import Bethe.IndexedScore

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}


variable (L : Law c W) (hc : 0 < c) (hf : L.FiniteMean) (hb : L.Zero)
include hc hf

theorem identity : value L = base L +
    log (1+c)/2 * (∫ x, excess x ∂experiment L) := by
  rw [← value_eq L hc,← base_eq L,← excess_eq L hc]
  exact L.bare.percolation_value hc (Tree.silent_bounded L.bounded) ((L.mean).mp hf) (fun _ => rfl)

theorem strict (hs : 0 < percolation L) : base L < value L := by
  rw [← value_eq L hc,← base_eq L]
  rw [← event_eq L hc] at hs
  exact L.bare.percolation_strict hc (Tree.silent_bounded L.bounded) (L.mean.mp hf)
    (fun _ => rfl) hs

include hb

theorem bound : (value L : EReal) ≤ L.bethe := by
  rw [L.bare_bethe hc hb,← value_eq L hc,EReal.coe_le_coe_iff]
  have hw := Tree.silent_bounded L.bounded
  exact (L.bare.percolate_local hc).upper hc hw (L.bare.theta_finite hc hw (L.mean.mp hf))

theorem percolates (hs : 0 < percolation L) : (base L:EReal) < L.bethe :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (strict L hc hf hs)) (bound L hc hf hb)

theorem iff_zero (h₁ : c < 1) : L.bethe = (base L:EReal) ↔ percolation L = 0 := by
  rw [L.bare_bethe hc hb,← base_eq L,← event_eq L hc,EReal.coe_eq_coe_iff]
  exact Tree.percolation_test hc h₁ (Tree.silent_bounded L.bounded) (L.mean.mp hf) (fun _ => rfl)

/-- Corollary 9 with independent decisions directly on the original
undirected edges. The root cluster is the set of connected vertices in
the retained graph. N is the number of open neighbors on infinite sides. -/
theorem percolation_formula :
    value L = base L + log (1+c)/2 *
      (∫ v, max ((count (trim v.1.1 v.2) v.1.2:ℝ)-2) 0 ∂experiment L) ∧
    (value L:EReal) ≤ L.bethe ∧
    (0 < percolation L → base L < value L) ∧
    (c < 1 → (L.bethe = (base L:EReal) ↔ ∀ᵐ v ∂experiment L, Finite (Cluster v))) := by
  refine ⟨identity L hc hf,bound L hc hf hb,strict L hc hf,fun h₁ => ?_⟩
  rw [iff_zero L hc hf hb h₁,percolation,measureReal_eq_zero_iff,ae_iff]
  simp only [not_finite_iff_infinite]

end
end Bethe.Net.Bond
