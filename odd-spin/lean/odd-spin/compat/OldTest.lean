-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Single

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p k L N : ℕ}

def unaryTest (F : Table κ p) (v : control L p) (e : κ) : Question L Unit where
  β := Aux v
  U := hidden v
  H y s := pay v (F e) (s ()) y

omit [Fintype κ] [Nonempty κ] in
lemma apart_unary (F : Table κ p) (v : control L p) (e : κ) (s : Unit → Source L) :
    apart (unaryTest F v e) s = edgeVal L F e (join v.1 (code (s ())) v.2.val) := by
  let g := fun z => pay v (F e) ((s ()).V (pathFst _ z)) (pathSnd _ z)
  have he := unary_realize (emptyLetter v) v.1 (F e) L (s ()).T
    (s ()).V (present v).U (present v).D (gridExponents L) (gridExponents_pos L)
    (gridExponents_last L) (s ()).inside
  simp only [(present v).code] at he
  refine Eq.trans ?_ (show backwardLog _ (KernelTower.prod _ (s ()).T (hidden v))
    (gridExponents L) g = _ from he)
  rw [← backwardLog_of_projects _ (invert_proj _ (hidden v) (fun i => (s i).T))]
  unfold apart observe
  congr 1; funext w
  change FinitePath (Aux v × ((i : Unit) → (s i).α)) (L+1) at w
  obtain ⟨hl,hr⟩ := invert_paths _ w
  unfold g
  rw [hl,hr]; rfl

lemma predict_unary (R : Population L N) (F : Table κ p) (v : control L p) :
    coinMean (fun e => predict R (unaryTest F v e)) = field F (mixing R.law R.src) v := by
  rw [← coin_mean,field_mix]
  unfold predict
  simp_rw [apart_unary,Function.comp_apply]
  rw [FiniteLaw.expect_comm]
  exact only_law (fun _ => R.law) (fun a =>
    FiniteLaw.uniform.expect (fun e => edgeVal L F e (join v.1 (code (R.src a)) v.2.val))) |>.trans
      (FiniteLaw.expect_congr _ fun _ => coin_mean _)

def oldTest (F : Table κ p) (j : Fin (p+1)) (v : control L p)
    (e : Fin k → κ) (c : κ) :=
  beside (starTest F j e (zeroPoint L)) (unaryTest F v c)

lemma predict_old (R : Population L N) (F : Table κ p) (j : Fin (p+1)) (v : control L p)
    (k : ℕ) :
    coinMean (fun c => (turns k).expect (fun e => predict R (oldTest F j v e c))) =
    proxy F j R.law R.src k + field F (mixing R.law R.src) v := by
  rw [← coin_mean,← predict_unary,← coin_mean (fun e => predict R (unaryTest F v e))]
  simp only [oldTest,predict_beside,predict_star,FiniteLaw.expect_add,FiniteLaw.expect_const]
  rfl

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
