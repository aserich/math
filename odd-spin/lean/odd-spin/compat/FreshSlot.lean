-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import UniformMove

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


/-!
Independent slots grouped into bounded batches. This representation uses
only N real root variables even if the number of potential clauses exceeds N.
-/
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

def swapAt (i : ι) : ((ι → β) × β) ≃ ((ι → β) × β) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

lemma resample (P : FiniteLaw β) (i : ι) (G : (ι → β) → ℝ) :
    (FiniteLaw.pi (fun _ : ι => P)).expect
      (fun z => P.expect (fun a => G (Function.update z i a))) =
    (FiniteLaw.pi (fun _ : ι => P)).expect G := by
  let Q := FiniteLaw.pi (fun _ : ι => P)
  let f := fun z : (ι → β) × β => Q.weight z.1 * (P.weight z.2 * G z.1)
  have he (z : (ι → β) × β) :
      f (swapAt i z) = Q.weight z.1 * (P.weight z.2 * G (Function.update z.1 i z.2)) := by
    change (∏ j, P.weight (Function.update z.1 i z.2 j)) *
      (P.weight (z.1 i) * G (Function.update z.1 i z.2)) =
        (∏ j, P.weight (z.1 j)) * (P.weight z.2 * G (Function.update z.1 i z.2))
    have ht : (∏ j ∈ Finset.univ.erase i, P.weight (Function.update z.1 i z.2 j)) =
        ∏ j ∈ Finset.univ.erase i, P.weight (z.1 j) := by
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,ht]
    rw [← Finset.mul_prod_erase _ (fun j => P.weight (z.1 j)) (Finset.mem_univ i)]
    ring
  have hh := (swapAt i).sum_comp f
  simp only [he,Fintype.sum_prod_type] at hh
  have hr : (∑ z, ∑ a, f (z,a)) = Q.expect G := by
    unfold f
    simp only [← Finset.mul_sum,← Finset.sum_mul,FiniteLaw.total,one_mul]
    rfl
  refine Eq.trans ?_ (hh.trans hr)
  unfold FiniteLaw.expect
  simp only [Finset.mul_sum]
  rfl

variable {N b : ℕ}

abbrev Stock (N b : ℕ) (β : Type) := Fin N → Fin b → β
abbrev Cell (N b : ℕ) := Fin N × Fin b

def iid (N b : ℕ) (P : FiniteLaw β) : FiniteLaw (Stock N b β) :=
  FiniteLaw.pi (fun _ : Fin N => FiniteLaw.pi (fun _ : Fin b => P))

def refill (z : Stock N b β) (i : Cell N b) (a : β) : Stock N b β :=
  Function.update z i.1 (Function.update (z i.1) i.2 a)

def fetch (z : Stock N b β) (i : Cell N b) := z i.1 i.2

omit [Fintype β] in
@[simp] lemma fetch_refill (z : Stock N b β) (i : Cell N b) (a : β) :
    fetch (refill z i a) i = a := by simp [fetch,refill]

omit [Fintype β] in
lemma fetch_other (z : Stock N b β) {i j : Cell N b} (h : j ≠ i) (a : β) :
    fetch (refill z i a) j = fetch z j := by
  unfold fetch refill
  by_cases hh : j.1 = i.1
  · have hh' : j.2 ≠ i.2 := fun hx => h (Prod.ext hh hx)
    simp [hh,Function.update_of_ne hh']
  · rw [Function.update_of_ne hh]

lemma iid_resample (P : FiniteLaw β) (i : Cell N b) (G : Stock N b β → ℝ) :
    (iid N b P).expect (fun z => P.expect (fun a => G (refill z i a))) =
      (iid N b P).expect G := by
  let Q := FiniteLaw.pi (fun _ : Fin b => P)
  unfold iid
  rw [← resample Q i.1 G,← resample Q i.1 (fun z => P.expect (fun a => G (refill z i a)))]
  apply FiniteLaw.expect_congr
  intro z
  simp only [refill,Function.update_self,Function.update_idem]
  exact resample P i.2 (fun r => G (Function.update z i.1 r))

lemma fresh (P : FiniteLaw β) (i : Cell N b) (G : Stock N b β → β → ℝ)
    (hg : ∀ z a c, G (refill z i a) c = G z c) :
    (iid N b P).expect (fun z => G z (fetch z i)) =
    (iid N b P).expect (fun z => P.expect (G z)) := by
  rw [← iid_resample P i (fun z => G z (fetch z i))]
  simp only [fetch_refill,hg]


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
