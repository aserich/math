module
public import Bethe.Sample

@[expose] public section
namespace Bethe.CM.Config
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {C : Config} {W c : ℝ} {D : Data W}


/-- Unlabelled perfect matchings. The domain is the actual set of stubs,
including stubs of parallel edges or loops at a common vertex. -/
def Matching (C : Config) :=
  {m : C.Stub → C.Stub // Function.Involutive m ∧ ∀ s, m s ≠ s}

instance : Fintype C.Matching := by unfold Matching;infer_instance
instance : MeasurableSpace C.Matching := ⊤
instance : MeasurableSingletonClass C.Matching := ⟨fun _ => trivial⟩

def Wire.matching (σ : C.Wire) : C.Matching :=
  ⟨σ.mate,σ.mate_mate,σ.mate_ne⟩

instance : Nonempty C.Matching := ⟨(Classical.arbitrary C.Wire).matching⟩

namespace Matching
variable (M : C.Matching)

abbrev Lower := {s : C.Stub // number s < number (M.val s)}

theorem order (s : C.Stub) : number s < number (M.val s) ∨ number (M.val s) < number s :=
  (lt_or_gt_of_ne (number_inj.ne (M.property.2 s).symm))

def read (z : M.Lower × Bool) : C.Stub := if z.2 then z.1.val else M.val z.1.val

theorem flip (s : M.Lower) (b : Bool) : M.read (s,!b) = M.val (M.read (s,b)) := by
  cases b <;> simp [read,M.property.1 _]

theorem complete : Function.Surjective M.read := by
  intro s
  rcases M.order s with h|h
  · exact ⟨(⟨s,h⟩,true),rfl⟩
  refine ⟨(⟨M.val s,by rw [M.property.1];exact h⟩,false),M.property.1 s⟩

theorem distinct (s t : M.Lower) : s.val ≠ M.val t.val := by
  intro h
  have hh := s.property
  rw [h,M.property.1] at hh
  exact (not_lt_of_ge t.property.le) hh

theorem faithful : Function.Injective M.read := by
  rintro ⟨s,_|_⟩ ⟨t,_|_⟩ h
  · exact Prod.ext (Subtype.ext (M.property.1.injective h)) rfl
  · exact False.elim (M.distinct t s h.symm)
  · exact False.elim (M.distinct s t h)
  exact Prod.ext (Subtype.ext h) rfl

def split : M.Lower × Bool ≃ C.Stub :=
  Equiv.ofBijective _ ⟨M.faithful,M.complete⟩

theorem card : Fintype.card M.Lower = Fintype.card C.E := by
  have h := Fintype.card_congr M.split
  rw [Fintype.card_prod,Fintype.card_bool,C.total_nat] at h
  omega

def realize : C.Wire where
  put := (Equiv.prodCongr (Fintype.equivOfCardEq M.card.symm) (Equiv.refl Bool)).trans M.split

theorem mate (s : C.Stub) : M.realize.mate s = M.val s := by
  obtain ⟨⟨e,b⟩,rfl⟩ := M.realize.put.surjective s
  rw [Wire.mate,Equiv.symm_apply_apply]
  exact M.flip ((Fintype.equivOfCardEq M.card.symm) e) b

@[simp] theorem realizes : M.realize.matching = M := Subtype.ext (funext M.mate)

end Matching
end
end Bethe.CM.Config
