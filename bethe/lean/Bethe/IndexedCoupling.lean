module
public import Bethe.IndexedRoute

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}

variable {u : Tape} {w : Labels.Ω} {hc : 0 < c} {L : Law c W}


abbrev Source := (ℕ × ℕ) ⊕ Address
abbrev sourceLaw : Measure (Source → Labels.Pair) := Measure.infinitePi (fun _ => Labels.labelLaw)

def wire (L : Law c W) (a : Net c W) (z : Hue) (i : ℕ) (s : Address) : Source :=
  if h : ∃ t : Path a i, addr L z t = s then Sum.inl (whereAt h.choose) else Sum.inr s

theorem same_wire (L : Law c W) (z : Hue) (t : Path a i) :
    wire L a z i (addr L z t) = Sum.inl (whereAt t) := by
  have he : ∃ s : Path a i, addr L z s = addr L z t := ⟨_,rfl⟩
  rw [wire,dite_eq_left he,addr_inj L a z i he.choose_spec]

theorem wire_inj (L : Law c W) (a : Net c W) (z : Hue) (i : ℕ) :
    Function.Injective (wire L a z i) := by
  intro s t h
  unfold wire at h
  split_ifs at h with hs ht ht
  · have hh := whereAt_inj a i (Sum.inl.inj h)
    exact hs.choose_spec.symm.trans ((congrArg (addr L z) hh).trans ht.choose_spec)
  exact Sum.inr.inj h

theorem paired (L : Law c W) (a : Net c W) (z : Hue) (i : ℕ) :
    ∃ (f : (Source → Labels.Pair) → Tape) (g : (Source → Labels.Pair) → Labels.Ω),
    MeasurePreserving f sourceLaw random ∧ MeasurePreserving g sourceLaw Labels.law ∧
    ∀ x, Linked L a z i (f x) (g x) := by
  refine ⟨fun x => x ∘ Sum.inl,fun x => x ∘ wire L a z i,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact Measurable.of_eval (fun _ => measurable_pi_apply _)
  · exact Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => Labels.labelLaw) Sum.inl_injective
  · exact Measurable.of_eval (fun _ => measurable_pi_apply _)
  · exact Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => Labels.labelLaw) (wire_inj L a z i)
  exact fun x t => congrArg x (same_wire L z t)

abbrev Exp (c W : ℝ) := Root c W × Tape
def experiment (L : Law c W) := L.μ.prod random
instance prob (L : Law c W) : IsProbabilityMeasure (experiment L) := by unfold experiment; infer_instance

/-- Fubini with a pointwise coupling, so no choice of a measurable
labelling across isomorphism classes is needed. -/
theorem law_transfer
    {f : State c W × Labels.Ω → ℝ≥0∞} {g : Exp c W → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a z i u w, Linked L a z i u w → f (a.seen z i,w) = g ((a,i),u)) :
    (∫⁻ x, f x ∂L.bare.seeds.μ) = ∫⁻ x, g x ∂experiment L := by
  change (∫⁻ x, f x ∂L.states.prod Labels.law) = ∫⁻ x, g x ∂L.μ.prod random
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hg.aemeasurable]
  refine L.expect_nn hf.lintegral_prod_right' ?_
  intro a z i
  obtain ⟨p,q,hp,hq,hl⟩ := paired L a z i
  have h₁ : Measurable fun w => f (a.seen z i,w) := hf.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable fun u => g ((a,i),u) := hg.comp (measurable_const.prodMk measurable_id)
  erw [← hq.lintegral_comp h₁,← hp.lintegral_comp h₂]
  exact lintegral_congr fun x => he _ _ _ _ _ (hl x)

end
end Bethe.Net.Bond
