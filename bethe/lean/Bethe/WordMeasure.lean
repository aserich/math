module
public import Bethe.WordIso

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}

namespace Data
variable (A : Data T c W)


theorem reversible : Net.Reversible (T.μ.map A.root) := by
  intro f hm he
  have hh : Measurable (Net.Pair.cost f) := Net.Pair.mcost hm
  have h₁ : Measurable fun v : Net.Root c W => ∑ j ∈ v.1.near v.2, f v.1 v.2 j :=
    meas_sum Net.Pair.mrow fun j => hh.comp (measurable_id.prodMk measurable_const)
  have h₂ : Measurable fun v : Net.Root c W => ∑ j ∈ v.1.near v.2, f v.1 j v.2 :=
    meas_sum Net.Pair.mrow fun j => (hh.comp Net.Pair.mrev).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_map h₁ A.mroot,lintegral_map h₂ A.mroot]
  let g (v : T.V) (i : ℕ) := f (A.net v) (idx [i]) (idx [])
  have hg (i : ℕ) : Measurable fun v => g v i := (hm _ _).comp A.mnet
  refine Eq.trans ?_ ((T.balance g hg).symm.trans ?_)
  · refine lintegral_congr fun v => ?_
    unfold root
    rw [A.center,sum_image idx_inj.injOn]
    exact sum_congr rfl fun i hi => A.reversed he hi
  refine lintegral_congr fun v => ?_
  unfold root
  rw [A.center,sum_image idx_inj.injOn]

/-- Every measured port presentation yields a unimodular law on
ordinary rooted trees, including all the auxiliary coordinates. -/
def law : Net.Law c W :=
  have : IsProbabilityMeasure (T.μ.map A.root) :=
    ⟨by rw [Measure.map_apply A.mroot MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  A.reversible.law

theorem measure : A.law.μ = T.μ.map A.root := rfl
theorem sample : MeasurePreserving A.root T.μ A.law.μ := ⟨A.mroot,rfl⟩

def bij (hl : T.visits v l) :
    ↥(T.ports (T.arrival v l)) ≃ ↥((A.net v).near (idx l)) :=
  Equiv.ofBijective
    (fun s => ⟨idx (step T v l s.val),by rw [A.near_idx];exact mem hl s.property⟩)
    ⟨fun i j he => Subtype.ext (port_inj T v l (idx.injective (congrArg Subtype.val he))),by
      rintro ⟨j,hj⟩
      rw [A.near_idx] at hj
      obtain ⟨_,i,hi,rfl⟩ := see hj
      exact ⟨⟨i,hi⟩,rfl⟩⟩

theorem code (P : Paint) (r : ℕ) (hl : T.visits v l) :
    T.code P r (T.arrival v l) = (A.net v).code P r (idx l) := by
  induction r generalizing l with
  | zero =>
    rw [Tree.code,Net.code,A.b_idx,A.near_idx,visible hl,
      card_image_of_injOn (idx.injective.comp (port_inj T v l)).injOn]
    rfl
  | succ r ih =>
    rw [Tree.code,Net.code,ih hl]
    refine congrArg number (Prod.ext rfl (bag_equiv.mpr ⟨A.bij hl,fun i => ?_⟩))
    obtain ⟨hv,he,_⟩ := step_laws hl i.property
    exact Prod.ext (congrArg P.mark (A.w_idx v l i.val).symm)
      ((congrArg (T.code P r) he.symm).trans (ih hv))

theorem same : A.law.tree.Same T := by
  intro P r f _
  rw [A.law.test_eq,Net.Law.test,A.measure,integral_map A.mroot.aemeasurable
    (meas_discrete f (Net.mcodes P r)).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun v => congrArg f
    (A.code P r (v:=v) (l:=[]) trivial).symm)

end Data
end
end Bethe.Tree.Numbering
