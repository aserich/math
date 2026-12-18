module
public import Bethe.GWDecoration

@[expose] public section
namespace Bethe.GW.Decor
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Orchard
variable {W c : ℝ} {D : Data W} {ξ : Law}

def erase (x : Raw W) : Orchard (Local W) := Prod.fst ∘ x

theorem merase : Measurable (erase (W:=W)) :=
  Measurable.of_eval (fun l => (measurable_pi_apply l).fst)

def keep (e : Local W) (_ : ℕ → Local W) := e

theorem erases (z : Local W × (ℕ → Raw W)) (c : ℝ) :
    erase (combine (emit c) z) = combine keep (z.1,erase ∘ z.2) := by
  funext l
  cases l <;> rfl

theorem mkeep : Measurable (Function.uncurry (keep (W:=W))) := measurable_fst

namespace Scheme
variable [D.Positive] (S : Scheme D c ξ)

theorem raw_map : MeasurePreserving erase S.μ (copies Addr (D.bonds.prod D.palm)) := by
  let η := D.bonds.prod D.palm
  let μ := S.μ.map erase
  let _ : IsProbabilityMeasure μ := map_prob S.μ merase
  have he : MeasurePreserving erase S.μ μ := ⟨merase,rfl⟩
  have hp := (MeasurePreserving.id η).prod (run he ℕ)
  have hc : MeasurePreserving (combine keep) (η.prod (copies ℕ μ)) μ := by
    refine ⟨mcombine mkeep,?_⟩
    rw [← hp.map_eq,Measure.map_map (mcombine mkeep) hp.measurable]
    have ha := he.comp S.step
    exact (Measure.map_congr (Eventually.of_forall fun z => (erases z c).symm)).trans ha.map_eq
  have ht : MeasurePreserving (combine keep) (η.prod (copies ℕ (copies Addr η))) (copies Addr η) :=
    MeasurePreserving.symm (openWord _) (product η)
  refine ⟨merase,recursive_unique hc ht ?_ mkeep⟩
  rw [Measure.map_map (measurable_pi_apply _) he.measurable,(single (D.bonds.prod D.palm) ([] : Addr)).map_eq]
  exact ((marked D c ξ).comp S.tip).map_eq

theorem no_extra : MeasurePreserving (fun x : good W c => erase x.val) S.law
    (copies Addr (D.bonds.prod D.palm)) := S.raw_map.comp S.include_map

/-- Forgetting auxiliary messages preserves the ordinary half-tree law. -/
def project (h : S.B.H) : D.branches.H := (h.1,fun i => erase (h.2 i).val)

theorem project_law :
    MeasurePreserving S.project S.B.ν D.branches.ν :=
  (MeasurePreserving.id D.palm).prod (run S.no_extra ℕ)

def arm (z : S.B.Arm) : D.branches.Arm := (z.1,S.project z.2)
def contract (v : S.B.V) : D.branches.V := (v.1,S.arm ∘ v.2)

set_option synthInstance.maxSize 512 in
theorem contract_law :
    MeasurePreserving S.contract S.B.vertices D.branches.vertices :=
  (MeasurePreserving.id D.sites).prod (run ((MeasurePreserving.id D.bonds).prod S.project_law) ℕ)

@[simp] theorem projected_tip (h : S.B.H) :
    D.branches.tip (S.project h) = S.B.tip h := rfl
@[simp] theorem projected_port (h : S.B.H) :
    D.branches.port (S.project h) = S.B.port h := rfl
@[simp] theorem projected_site (h : S.B.H) :
    D.branches.site (S.project h) = S.B.site h := rfl
@[simp] theorem projected_limbs (h : S.B.H) :
    D.branches.limbs (S.project h) = S.arm ∘ S.B.limbs h := rfl

theorem projected_close (t : Tip W) (z : ℕ → S.B.Arm) :
    S.project (S.B.close t z) = D.branches.close t (S.arm ∘ z) := by
  apply D.branches.openAt.injective
  change (D.branches.tip (S.project (S.B.close t z)),
    D.branches.limbs (S.project (S.B.close t z))) = _
  rw [projected_tip,projected_limbs,Branch.tip,Branch.limbs,Branch.open_close,Branch.open_close]

theorem projected_own (v : S.B.V) (i : ℕ) :
    S.project (S.B.own v i) = D.branches.own (S.contract v) i :=
  S.projected_close _ _

theorem projected_attach (h : S.B.H) (e : Bond W) (g : S.B.H) :
    S.contract (S.B.attach h e g) = D.branches.attach (S.project h) e (S.project g) := by
  unfold contract Branch.attach
  rw [projected_port,projected_site,projected_limbs]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i = S.B.port h <;> simp [splice,hi,arm]

theorem projected_move (v : S.B.V) (i : ℕ) :
    S.contract (S.B.move v i) = D.branches.move (S.contract v) i := by
  rw [Branch.move,S.projected_attach,projected_own]
  rfl

end Scheme

end
end Bethe.GW.Decor
