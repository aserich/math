module
public import Bethe.RawTransport
public import Bethe.Code
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


/-- The measured space of forests is a Borel image of an explicitly
measurable subset of a countable product of standard Borel spaces. -/
abbrev Rows := (ℕ → Finset ℕ) × (ℕ → ℝ) × (ℕ → ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℕ → ℝ)

def valid (c W : ℝ) : Set Rows := {v |
    (∀ i, ∀ j ∈ v.1 i, i ∈ v.1 j) ∧ Acyclic v.1 ∧
    (∀ i, ∀ j ∈ v.1 i, v.2.2.1 i j = v.2.2.1 j i) ∧
    (∀ i, v.2.1 i ∈ Set.Icc 0 W) ∧
    (∀ i j, v.2.2.1 i j ∈ Set.Icc 0 W) ∧
    ∀ i, Allowed c (v.2.2.2.1 i)}

theorem rows_edge (i j : ℕ) : MeasurableSet {v : Rows | j ∈ v.1 i} :=
  (measurableSet_mem_finset j).preimage ((measurable_pi_apply i).comp measurable_fst)

theorem rows_path (i : ℕ) (d : Option ℕ) (l : List ℕ) :
    MeasurableSet {v : Rows | Reduced v.1 i d l} := by
  induction l generalizing i d with
  | nil => exact ms_const True
  | cons j l ih =>
    simp only [Reduced]
    exact (rows_edge i j).inter ((ms_const _).inter (ih _ _))

theorem rows_weight (i j : ℕ) : Measurable fun v : Rows => v.2.2.1 i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd.snd.fst)

theorem valid_borel (c W : ℝ) : MeasurableSet (valid c W) := by
  unfold valid Acyclic
  simp only [Set.ofPred_and]
  refine (ms_all fun i => ms_all fun j => (rows_edge i j).imp (rows_edge j i)).inter ?_
  refine (ms_all fun i => ms_all fun l => ms_all fun k =>
    (rows_path i none l).imp ((rows_path i none k).imp (ms_const (l.getLastD i = k.getLastD i → l = k)))).inter ?_
  refine (ms_all fun i => ms_all fun j => (rows_edge i j).imp
    (measurableSet_eq_fun (rows_weight i j) (rows_weight j i))).inter ?_
  have hb (i : ℕ) : Measurable fun v : Rows => v.2.1 i :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hx (i : ℕ) : Measurable fun v : Rows => v.2.2.2.1 i :=
    (measurable_pi_apply i).comp measurable_snd.snd.snd.fst
  refine (ms_all fun i => measurableSet_Icc.preimage (hb i)).inter ?_
  exact (ms_all fun i => ms_all fun j => measurableSet_Icc.preimage (rows_weight i j)).inter
    (ms_all fun i => measurableSet_Icc.preimage (hx i))

def parse (v : valid c W) : Net c W where
  near := v.val.1
  b := v.val.2.1
  w := v.val.2.2.1
  x := v.val.2.2.2.1
  u := v.val.2.2.2.2
  sym := v.property.1
  forest := v.property.2.1
  flip := v.property.2.2.1
  hb := v.property.2.2.2.1
  hw := v.property.2.2.2.2.1
  hx := v.property.2.2.2.2.2

theorem mparse : Measurable (parse (c:=c) (W:=W)) := measurable measurable_subtype_coe

theorem parse_full : Function.Surjective (parse (c:=c) (W:=W)) :=
  fun a => ⟨⟨a.arr,a.sym,a.forest,a.flip,a.hb,a.hw,a.hx⟩,rfl⟩

abbrev Pair (c W : ℝ) := Root c W × ℕ
abbrev Signature := ℕ → ℕ

theorem analytic {s : Set (Pair c W)} {F : Pair c W → Signature}
    (hs : MeasurableSet s) (hF : Measurable F) : AnalyticSet (F '' s) := by
  let g : (↥(valid c W) × ℕ) × ℕ → Pair c W := fun x => ((parse x.1.1,x.1.2),x.2)
  have hg : Measurable g :=
    ((mparse.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have he : Function.Surjective g := by
    rintro ⟨⟨a,i⟩,j⟩
    obtain ⟨v,rfl⟩ := parse_full a
    exact ⟨((v,i),j),rfl⟩
  have : StandardBorelSpace Rows := by
    unfold Rows
    apply StandardBorelSpace.prod
  have := (valid_borel c W).standardBorel
  have hh := (hs.preimage hg).analyticSet_image (hF.comp hg)
  rwa [Set.image_comp,Set.image_preimage_eq _ he] at hh

/-- Borel separation lets a measurable invariant event descend to its
fingerprint even when no canonical labelling was chosen. -/
theorem descend_event {s t : Set (Pair c W)} {F : Pair c W → Signature}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hF : Measurable F)
    (he : ∀ a ∈ s, ∀ b ∈ s, F a = F b → (a ∈ t ↔ b ∈ t)) :
    ∃ B, MeasurableSet B ∧ ∀ a ∈ s, (F a ∈ B ↔ a ∈ t) := by
  have hd : Disjoint (F '' (s ∩ t)) (F '' (s ∩ tᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
    exact hb.2 ((he b hb.1 a ha.1 h).mpr ha.2)
  obtain ⟨B,h₁,h₂,h₃⟩ := (analytic (hs.inter ht) hF).measurablySeparable
    (analytic (hs.inter ht.compl) hF) hd
  refine ⟨B,h₃,fun a ha => ⟨fun h => ?_,fun hh => h₁ ⟨a,⟨ha,hh⟩,rfl⟩⟩⟩
  by_contra hn
  exact Set.disjoint_left.mp h₂.symm h ⟨a,⟨ha,hn⟩,rfl⟩

end
end Bethe.Net
