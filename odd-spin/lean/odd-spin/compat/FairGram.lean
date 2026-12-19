-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Batch

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Fusion

open PartOneProof.Kernel

variable {p L : ℕ}

def randomSigns : List (control L p) → Batch (Message κ L p)
  | [] => Batch.empty _
  | v::vs => Batch.merge ⟨κ,FiniteLaw.uniform,fun e => [(v,e)]⟩ (randomSigns vs)

lemma random_cons (v : control L p) (vs : List (control L p)) (g : List (Message κ L p) → ℝ) :
    (randomSigns (v::vs)).avg g =
      (randomSigns vs).avg (fun xs => coinMean fun e => g ((v,e)::xs)) := by
  rw [randomSigns,Batch.avg_merge,Batch.avg_swap]
  rfl

lemma random_avg (vs : List (control L p)) (g : List (Message κ L p) → ℝ) :
    (randomSigns vs).avg g = signedAvg vs g := by
  induction vs generalizing g with
  | nil => exact Batch.avg_empty _
  | cons v vs ih => rw [random_cons,signedAvg,ih]

lemma random_right {F : Table κ p} (hr : Reversible F) (vs : List (control L p)) (g : List (Message κ L p) → ℝ) :
    (randomSigns vs).avg (fun ys => g (ys.map (flipSign hr))) = (randomSigns vs).avg g := by
  induction vs generalizing g with
  | nil => simp [randomSigns,Batch.avg_empty]
  | cons v vs ih =>
    rw [random_cons,random_cons]
    refine Eq.trans ?_ (ih (fun xs => coinMean fun e => g ((v,e)::xs)))
    congr 1; funext xs
    simp only [List.map_cons,coinMean,flipSign,FiniteLaw.expect_uniform]
    exact congrArg (fun x : ℝ => x / Fintype.card κ) (Equiv.sum_comp (hr.choose v.1)
      (fun e => g ((v,e)::xs.map (flipSign hr))))

lemma random_concat (vs ws : List (control L p)) (g : List (Message κ L p) → ℝ) :
    (randomSigns vs).avg (fun xs => (randomSigns ws).avg (fun ys => g (xs++ys))) =
      (randomSigns (vs++ws)).avg g := by
  induction vs generalizing g with
  | nil => simp [randomSigns,Batch.avg_empty]
  | cons v vs ih =>
    rw [random_cons,List.cons_append,random_cons,← ih]
    congr 1; funext xs
    rw [← coin_mean]
    simp_rw [← coin_mean]
    exact FiniteLaw.expect_comm _ _ (fun e y => g ((v,e)::(xs++(randomSigns ws).items y)))

def defect {A : Type} (G : List A → ℝ) (xs ys : List A) := G xs + G ys - G (xs ++ ys)

theorem fairGram {F : Table κ p} (hr : Reversible F) (L : ℕ) :
    Represented (defect (fairStar (L := L) F)) := by
  have ha := Batch.avg_gram ((grid_gap L).pullback (bundle F)) randomSigns
  refine ha.congr ?_
  intro vs ws
  have hw (xs : List (Message κ L p)) := random_right hr ws (fun ys => star F (xs ++ ys))
  simp_rw [joined hr,Batch.avg_sub,Batch.avg_add,Batch.avg_const,
    hw]
  rw [random_concat]
  simp only [random_avg,defect,fairStar]

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
