module
public import UE.Catalogue

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

variable [NeZero q] (H : Finset (V → Fin q) → Prop)

def assess (x : Table V m k) :=
  chance (uniformLaw (Config (Catalogue q k) m)) fun s => H (pool (entire q k) (x,s))

theorem assess_nn (x : Table V m k) : 0 ≤ assess H x := chance_nn ..

theorem reorder (x : Table V m k) (g : Equiv.Perm (Fin m)) :
    assess H (x ∘ g) = assess H x := by
  let e := Equiv.arrowCongr g.symm (Equiv.refl (Catalogue q k))
  rw [assess,assess,chance,chance,← Dist.uniform_comp e]
  apply Dist.eq
  intro s
  change mask (H (pool (entire q k) (x ∘ g,s ∘ g))) = _
  apply congrArg mask
  apply congrArg H
  ext z
  simp only [pool,mem_filter,mem_univ,true_and,solves,Function.comp_apply]
  constructor
  · intro h i
    simpa using h (g.symm i)
  exact fun h i => h (g i)

theorem reorient (x : Table V m k) (g : Fin m → Equiv.Perm (Fin k)) :
    assess H (fun i => x i ∘ g i) = assess H x := by
  let e := Equiv.piCongrRight (fun i => turn (q := q) (g i))
  rw [assess,assess,chance,chance]
  refine Eq.trans ?_ (Dist.uniform_comp e _)
  apply Dist.eq
  intro s
  change mask _ = mask (H (pool (entire q k) (x,fun i => turn (g i) (s i))))
  apply congrArg mask
  apply congrArg H
  ext z
  simp only [pool,mem_filter,mem_univ,true_and,solves,turn_test,Function.comp_assoc]

def displayRows (b : Arrange V k) (y : Config (Slice V k) m) : Table V m k :=
  fun i => layout b (y i)

theorem any_order (b b' : Arrange V k) (y : Config (Slice V k) m) :
    assess H (displayRows b y) = assess H (displayRows b' y) := by
  let g (i : Fin m) := (b (y i)).trans (b' (y i)).symm
  have he : displayRows b y = (fun i => displayRows b' y i ∘ g i) := by
    funext i j
    exact (congrArg Subtype.val ((b' (y i)).apply_symm_apply (b (y i) j))).symm
  rw [he,reorient]

theorem over_marks [Nonempty V] (mode : Sampling) (m k : ℕ) :
    chance (law (entire q k) mode V m) (fun X => H (pool (entire q k) X)) =
      (iid (slots mode V k) m).E (assess H) := by
  rw [chance,law,Dist.prod_E]
  have he : (entire q k).law = uniformLaw (Catalogue q k) := rfl
  rw [he,iid_uniform]
  rfl

end
end UE

