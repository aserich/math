module
public import Bethe.RawLocalLimit

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {D : Lens W} {L M : Law c W} {P : Paint} {r : ℕ}

theorem lens_exists (W : ℝ) : Nonempty (Lens W) := by
  choose A ha using fun n => fine_exists W (Tree.bias_pos n)
  let P (n : ℕ) := Nat.rec (motive:=fun _ => Paint) (A 0)
    (fun m p => p.join (A (m+1))) n
  have he {m n} (h : m ≤ n) : ∀ x y, (P n).mark x = (P n).mark y → (P m).mark x = (P m).mark y := by
    induction h with
    | refl => exact fun _ _ e => e
    | step _ ih => exact fun x y e => ih x y (Prod.mk.inj (number_inj e)).1
  refine ⟨P,fun h => he h,fun n x hx y hy e => ha n x hx y hy ?_⟩
  cases n
  · exact e
  · exact (Prod.mk.inj (number_inj e)).2

def Lens.root (D : Lens W) (s : Root c W) := D.profile s.1 s.2
theorem Lens.mroot (D : Lens W) : Measurable (D.root (c:=c)) :=
  Measurable.of_eval (fun n => mcodes (D.P n) n)

theorem Law.test_event (L : Law c W) (P : Paint) (n : ℕ) (A : Set ℕ) :
    L.test P n (A.indicator (fun _ => (1:ℝ))) =
      (L.μ {v | v.1.code P n v.2 ∈ A}).toReal := by
  have he : MeasurableSet {v : Root c W | v.1.code P n v.2 ∈ A} :=
    (Set.to_countable A).measurableSet.preimage (mcodes _ _)
  exact integral_indicator_one he

theorem Law.Same.tests (h : L.Same M) (P : Paint) (n : ℕ) (A : Set ℕ) :
    L.μ {v | v.1.code P n v.2 ∈ A} = M.μ {v | v.1.code P n v.2 ∈ A} := by
  have hh := h P n (A.indicator (fun _ => (1:ℝ))) (fun i => by
    simp only [Set.indicator]
    split <;> simp)
  rw [Law.test_event,Law.test_event] at hh
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal hh).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

theorem Law.Same.profiles (h : L.Same M) (D : Lens W) :
    L.μ.map D.root = M.μ.map D.root := by
  let S (s : Finset ℕ) := (L.μ.map D.root).map (fun z : Signature => s.restrict z)
  have he : IsProjectiveLimit (L.μ.map D.root) S := fun _ => rfl
  refine he.unique ?_
  intro s
  change Measure.map _ _ = Measure.map _ _
  rw [Measure.map_map s.measurable_restrict D.mroot,Measure.map_map s.measurable_restrict D.mroot]
  ext B hB
  let n := s.sup id
  let A := (fun z : Root c W => D.root z n) ''
    {z | s.restrict (D.root z) ∈ B}
  have hh (v : Root c W) : s.restrict (D.root v) ∈ B ↔ v.1.code (D.P n) n v.2 ∈ A := by
    refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
    rintro ⟨z,hz,he⟩
    have ht : s.restrict (D.root v) = s.restrict (D.root z) := by
      funext j
      have hj : j.val ≤ n := le_sup (f:=id) j.property
      exact code_map (code_mono he.symm hj) (D.finer hj)
    rw [ht];exact hz
  rw [Measure.map_apply (s.measurable_restrict.comp D.mroot) hB,
    Measure.map_apply (s.measurable_restrict.comp D.mroot) hB]
  exact (congrArg M.μ (Set.ext hh)).trans
    ((h.tests (D.P n) n A).symm.trans (congrArg L.μ (Set.ext hh).symm))

def RootEvent (hc : 0 < c) (E : Set (Root c W)) :=
  ∀ {a b : Net c W} (e : Iso (plain hc a) (plain hc b)), ∀ i ∈ e.dom,
    ((a,i) ∈ E ↔ (b,e.e i) ∈ E)

theorem Lens.isomorphic (D : Lens W) (hc : 0 < c) (v w : Root c W) (h : D.root v = D.root w) :
    ∃ e : Iso (plain hc v.1) (plain hc w.1), v.2 ∈ e.dom ∧ e.e v.2 = w.2 := by
  obtain ⟨e,he⟩ := Lens.aligned (D:=D) (a:=v.1) (b:=w.1) (i:=v.2) (j:=w.2) h
  let s : Link D v.1 w.1 := ⟨_,_,h,e,he⟩
  exact ⟨s.iso hc,Relation.ReflTransGen.refl,congrArg Link.y s.at_root⟩

theorem Law.Same.prob (h : L.Same M) {hc : 0 < c} {E : Set (Root c W)}
    (hm : MeasurableSet E) (he : RootEvent hc E) : L.μ E = M.μ E := by
  obtain ⟨D⟩ := lens_exists W
  obtain ⟨A,hA,hg⟩ := descend_event (s:=Set.univ) MeasurableSet.univ
    (hm.preimage measurable_fst) (D.mroot.comp measurable_fst)
    (by
      intro v _ w _ hv
      obtain ⟨g,hi,hh⟩ := D.isomorphic hc v.1 w.1 hv
      have hk := he g _ hi
      rw [hh] at hk
      exact hk)
  have hs : D.root ⁻¹' A = E := Set.ext fun v => hg (v,0) trivial
  have ht := congrArg (fun m : Measure Signature => m A) (h.profiles D)
  simpa only [Measure.map_apply D.mroot hA,hs] using ht

end
end Bethe.Net
