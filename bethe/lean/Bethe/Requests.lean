module
public import Bethe.ForcePair

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

/-- Distinct requested ordered pairs, disjoint even across sides. -/
structure Request (C : Config) (I : Type) where
  a : I → C.Stub
  b : I → C.Stub
  ia : Function.Injective a
  ib : Function.Injective b
  apart : ∀ i j, a i ≠ b j

namespace Request
variable {C : Config} {I : Type} (R : Request C I)

def holds (σ : C.Wire) := ∀ i, σ.mate (R.a i) = R.b i

theorem edges {σ : C.Wire} (h : R.holds σ) : Function.Injective (fun i => σ.edge (R.a i)) := by
  intro i j he
  rcases σ.edge_cases he with he|he
  · exact R.ia he
  exact False.elim (R.apart j i (he.symm.trans (h i)))

def good (S : Finset I) := univ.filter (fun σ : C.Wire => ∀ i ∈ S, σ.mate (R.a i) = R.b i)

theorem mem {S : Finset I} {σ : C.Wire} :
    σ ∈ R.good S ↔ ∀ i ∈ S, σ.mate (R.a i) = R.b i := by simp [good]

theorem extend {S : Finset I} {j : I} (hj : j ∉ S) :
    (R.good S).card ≤ (R.good (insert j S)).card * Fintype.card C.Stub := by
  rw [← card_univ (α:=C.Stub),← card_product]
  refine card_le_card_of_injOn (fun σ => σ.force (R.a j) (R.b j)) ?_
    (Config.Wire.force_inj ..).injOn
  intro σ hσ
  exact mem_product.mpr ⟨R.mem.mpr (by
    rw [forall_mem_insert]
    refine ⟨σ.force_pair (R.apart j j),fun i hi => ?_⟩
    have hn : i ≠ j := fun e => hj (e ▸ hi)
    exact σ.force_other ((R.mem.mp hσ) i hi) (R.ia.ne hn) (R.apart i j)
      (R.apart j i).symm (R.ib.ne hn)),mem_univ _⟩

theorem count (ht : 0 < C.total) (S : Finset I) :
    C.total⁻¹ ^ S.card * (Fintype.card C.Wire:ℝ) ≤ (R.good S).card := by
  induction S using Finset.induction_on with
  | empty => simp [good]
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj,pow_succ,mul_comm _ C.total⁻¹,mul_assoc,
      inv_mul_le_iff₀ ht,mul_comm C.total]
    exact ih.trans (by exact_mod_cast R.extend hj)

/-- The switching lower bound suffices at each fixed exploration size. -/
theorem probability [Fintype I] (ht : 0 < C.total) :
    C.total⁻¹ ^ Fintype.card I ≤ (equiprobable C.Wire).real {σ | R.holds σ} := by
  rw [uniform_real,le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α:=C.Wire))]
  have he : univ.filter R.holds = R.good univ := by ext; simp [holds,good]
  rw [he,← card_univ (α:=I)]
  exact R.count ht univ

end Request
end
end Bethe.CM
