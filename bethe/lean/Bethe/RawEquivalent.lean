module
public import Bethe.RawUniqueness

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

/-- Agreement on every measurable rooted isomorphism class event,
ignoring auxiliary decorations and unused vertices. -/
def SameUnderlying (hc : 0 < c) (μ ν : Measure (Root c W)) :=
  ∀ E, MeasurableSet E → RootEvent hc E → μ E = ν E

theorem code_event (hc : 0 < c) (P : Paint) (r : ℕ) (B : Set ℕ) :
    RootEvent hc {v : Root c W | v.1.code P r v.2 ∈ B} := by
  intro a b e i hi
  have he := (same_code (a:=a) (b:=plain hc a) rfl rfl rfl P r i).trans
    ((e.code_eq P r hi).trans (same_code (a:=plain hc b) (b:=b) rfl rfl rfl P r _))
  change a.code P r i ∈ B ↔ b.code P r (e.e i) ∈ B
  rw [he]

variable {ν : Measure (Root c W)} {L J : Law c W} {hc : 0 < c} {hW : 0 ≤ W}

theorem SameUnderlying.to_tests (hs : SameUnderlying hc L.μ ν) : extendsLaw ν L := by
  intro P r f _
  let g (v : Root c W) := v.1.code P r v.2
  have h : Measurable g := mcodes _ _
  have he : L.μ.map g = ν.map g := by
    ext E hm
    rw [Measure.map_apply h hm,Measure.map_apply h hm]
    exact hs _ (hm.preimage h) (code_event hc P r E)
  have hf : Measurable f := measurable_of_countable f
  exact (integral_map h.aemeasurable hf.aestronglyMeasurable).symm.trans
    ((congrArg (fun m => ∫ i, f i ∂m) he).trans (integral_map h.aemeasurable hf.aestronglyMeasurable))

theorem Law.same_iff_underlying (hc : 0 < c) :
    L.Same J ↔ SameUnderlying hc L.μ J.μ :=
  ⟨fun h _ hm he => h.prob hm he, fun h => h.to_tests⟩

theorem erase_event (hc : 0 < c) {E : Set (Root c W)} (he : RootEvent hc E) :
    erase hc ⁻¹' E = E := by
  ext v
  let e : Iso (plain hc v.1) (plain hc (plain hc v.1)) :=
    ⟨Set.univ,id,Function.injective_id.injOn,fun _ _ _ _ => trivial,fun _ _ => image_id,
      fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  exact (he e v.2 trivial).symm

theorem weak.extends_iff_underlying [IsProbabilityMeasure ν] {U : ℕ → Tree}
    (h : weak ν hc hW U) :
    extendsLaw ν L ↔ SameUnderlying hc L.μ ν := by
  refine ⟨fun hL E hm he => ?_,fun hs => hs.to_tests⟩
  have ht := ((h.extends_iff L).mp hL).prob hm he
  change (ν.map (erase hc)) E = L.μ E at ht
  rw [Measure.map_apply (merase hc) hm,erase_event hc he] at ht
  exact ht.symm

theorem Law.test_point (L J : Law c W) {r : ℕ} {C : ℝ} {F : ∀ T : Tree, T.V → ℝ}
    (h : Tree.BallTest r C F) (a : Net c W) (z y : Hue) (i : ℕ) :
    F L.tree (a.seen z i) = F J.tree (a.seen y i) := by
  by_contra hn
  obtain ⟨δ,hd,hδ⟩ := h.cont L.tree (a.seen z i) _ (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨P,hP⟩ := fine_exists W hd
  exact lt_irrefl _ (hδ J.tree _ (Tree.Ball.close_of_code
    ((L.code_eq P r a z i).symm.trans (J.code_eq P r a y i)) hP L.bounded J.bounded))

theorem Law.test_integral (L : Law c W) (hc : 0 < c) (hW : 0 ≤ W)
    {r : ℕ} {C : ℝ} {F : ∀ T : Tree, T.V → ℝ} (h : Tree.BallTest r C F) :
    (∫ v, F L.tree v ∂L.tree.μ) = ∫ s, F (ambient hc hW).tree (point s) ∂L.μ :=
  L.expect (h.meas _) fun a z i => L.test_point _ h a z 0 i

theorem Law.weak_iff (L : Law c W) (hc : 0 < c) (hW : 0 ≤ W)
    {G : ℕ → Graph} {M : ∀ n, Model (G n)} :
    WeakLocal M L.tree ↔ WeakBalls M L.μ hc hW := by
  exact ⟨fun h r C F hF => (L.test_integral hc hW hF) ▸ h r C F hF,
    fun h r C F hF => (L.test_integral hc hW hF).symm ▸ h r C F hF⟩

end
end Bethe.Net
