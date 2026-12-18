module
public import Bethe.BranchWords

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


/-- Replace all fields by zero, leaving even the unreachable states
unchanged in every other coordinate. -/
abbrev silent (T : Tree) : Tree :=
  {T with b := fun _ => 0, mb := measurable_const, hb := fun _ => le_rfl}

theorem silent_bounded (h : T.Bounded W) : T.silent.Bounded W :=
  ⟨h.1,fun _ => h.1,h.2.2⟩

theorem silent_same (h : ∀ᵐ v ∂T.μ, T.b v = 0) : T.silent.Same T := by
  intro P r f _
  have he : ∀ᵐ v ∂T.μ, T.silent.code P r v = T.code P r v := by
    induction r with
    | zero =>
      filter_upwards [h] with v hv
      rw [code,code,hv]
      rfl
    | succ r ih =>
      filter_upwards [ih,T.ae_move ih] with v hv ht
      exact code_intro hv (Equiv.refl _) (fun _ => rfl) (fun i => ht i.val i.property)
  exact integral_congr_ae (he.mono fun _ hv => congrArg f hv)

end
end Bethe.Tree

namespace Bethe.Net.Law
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical ENNReal

variable {c W : ℝ} (L : Law c W)

def Zero := ∀ᵐ v ∂L.μ, v.1.b v.2 = 0
def FiniteMean := Integrable (fun v => ((v.1.near v.2).card:ℝ)) L.μ

abbrev bare := L.tree.silent

theorem mean : L.FiniteMean ↔ L.bare.FiniteMean := by
  have hm : Measurable (fun s : Root c W => ((s.1.near s.2).card:ℝ)) :=
    meas_discrete (fun s : Finset ℕ => (s.card:ℝ)) Pair.mrow
  have ht := L.sample.integrable_comp (meas_discrete (fun n : ℕ => (n:ℝ))
    L.tree.mdegree).aestronglyMeasurable
  have hh : (fun r : Root c W × Hue => (L.tree.degree (draw r):ℝ)) =
      (fun r => ((r.1.1.near r.1.2).card:ℝ)) := by
    funext r
    exact congrArg Nat.cast (card_image_of_injOn (r.1.1.rank_inj r.2 r.1.2))
  have hs : MeasurePreserving Prod.fst (L.μ.prod colors) L.μ := measurePreserving_fst
  refine (hs.integrable_comp hm.aestronglyMeasurable).symm.trans ?_
  refine Iff.trans ?_ ht
  exact iff_of_eq (congrArg (fun f => Integrable f (L.μ.prod colors)) hh.symm)

theorem bare_same (h : L.Zero) : L.bare.Same L.tree := by
  apply Tree.silent_same
  refine (ae_map_iff mdraw.aemeasurable (measurableSet_eq_fun State.mfield measurable_const)).mpr ?_
  exact (measurePreserving_fst (ν:=colors)).quasiMeasurePreserving.ae h

theorem bare_bethe (hc : 0 < c) (h : L.Zero) : L.bethe = (L.bare.bethe c:EReal) := by
  rw [L.bethe_eq hc,(L.bare_same h).bethe]

end
end Bethe.Net.Law
