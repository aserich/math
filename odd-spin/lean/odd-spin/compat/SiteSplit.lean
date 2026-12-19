-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PhysicalBoard

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}

/-- We can duplicate each fresh auxiliary tower at every site and retain
only the copy designated by the sampled site label. -/
structure Strip (L N : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  T : KernelTower Ω (L+1)
  V : FinitePath Ω (L+1) → Spin
  H : Site N → FinitePath Ω (L+1) → ℝ

attribute [instance] Strip.finite

def Packs (S : State κ L N b p) (z : Supply κ N b p) (U : Strip L N) :=
  ∃ f : (Site N → U.Ω) → S.Ω,
    KernelTower.Projects f (L+1) (KernelTower.pi _ (fun _ => U.T)) S.T ∧
    ∀ y, (∀ j, S.V j (pathMap f _ y) = U.V (FinitePath.proj _ y j)) ∧
      S.H z (pathMap f _ y) = ∑ j, U.H j (FinitePath.proj _ y j)

omit [Fintype κ] [Nonempty κ] in
theorem Packs.split {S : State κ L N b p} {z : Supply κ N b p} {U : Strip L N}
    (h : Packs S z U) :
    backwardLog _ S.T (gridExponents L) (S.H z) =
    ∑ j, backwardLog _ U.T (gridExponents L) (U.H j) := by
  obtain ⟨f,hf,hh⟩ := h
  rw [← backwardLog_of_projects _ hf,← backwardLog_pi_sum _ (fun _ => U.T)]
  congr 1
  funext y
  exact (hh y).2

abbrev emptyStrip (L N : ℕ) : Strip L N where
  Ω := Spin
  T := emptyTower _ (L+1)
  V := leaf L
  H _ _ := 0

lemma empty_product (N l : ℕ) :
    KernelTower.pi l (fun _ : Site N => emptyTower Spin l) = emptyTower (Config N) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    apply Prod.ext
    · exact FiniteLaw.pi_uniform
    · funext _
      exact ih

lemma leaf_proj {Ω ι : Type} (L : ℕ) (y : FinitePath (ι → Ω) (L+1)) (j : ι) :
    leaf L (FinitePath.proj (α := fun _ => Ω) _ y j) = leaf L y j := by
  induction L with
  | zero => rfl
  | succ L ih => exact ih y.2

omit [Fintype κ] [Nonempty κ] in
lemma empty_pack (z : Supply κ N b p) :
    Packs (bare L N b p) z (emptyStrip L N) := by
  refine ⟨id,?_,?_⟩
  · dsimp only [emptyStrip,bare]
    erw [empty_product N (L+1)]
    exact KernelTower.Projects.refl _ _
  · intro y
    dsimp only [emptyStrip,bare]
    erw [pathMap_id]
    exact ⟨fun j => (leaf_proj L y j).symm, by simp⟩

def hostCost (U : Strip L N) (d : Draw κ N p) (F : Table κ p) (v : control L p)
    (j : Site N) (w : FinitePath U.Ω (L+1)) (y : FinitePath (Aux v) (L+1)) :=
  if j = d.site then
    if d.lit then pay v (F d.sign) (U.V w) y else 0
  else 0

abbrev extend (U : Strip L N) (d : Draw κ N p) (F : Table κ p) (v : control L p) :
    Strip L N where
  Ω := U.Ω × Aux v
  T := KernelTower.prod _ U.T (hidden v)
  V w := U.V (pathFst _ w)
  H j w := U.H j (pathFst _ w) + hostCost U d F v j (pathFst _ w) (pathSnd _ w)

section
variable {Ω Γ Y ι : Type}

def fuse (f : (ι → Γ) → Ω) (j : ι) (x : ι → Γ × Y) := (f (fun i => (x i).1), (x j).2)

lemma pathFst_fuse (f : (ι → Γ) → Ω) (j : ι) (l : ℕ) (y : FinitePath (ι → Γ × Y) l) :
    pathFst l (pathMap (fuse f j) l y) =
      pathMap f l (pathMap (fun x i => (x i).1) l y) := by
  induction l with
  | zero => rfl
  | succ l ih => exact Prod.ext rfl (ih y.2)

lemma pathSnd_fuse (f : (ι → Γ) → Ω) (j : ι) (l : ℕ) (y : FinitePath (ι → Γ × Y) l) :
    pathSnd l (pathMap (fuse f j) l y) =
    pathSnd l (FinitePath.proj (α := fun _ => Γ × Y) l y j) := by
  induction l with
  | zero => rfl
  | succ l ih => exact Prod.ext rfl (ih y.2)

lemma proj_first (l : ℕ) (y : FinitePath (ι → Γ × Y) l) (j : ι) :
    FinitePath.proj (α := fun _ => Γ) l (pathMap (fun x i => (x i).1) l y) j =
    pathFst l (FinitePath.proj (α := fun _ => Γ × Y) l y j) := by
  induction l with
  | zero => rfl
  | succ l ih => exact Prod.ext rfl (ih y.2)

end

omit [Fintype κ] [Nonempty κ] in
theorem Packs.step {S : State κ L N b p} {z : Supply κ N b p} {U : Strip L N}
    (h : Packs S z U) (i : Cell N b) (F : Table κ p) (v : control L p) :
    Packs (receive S i F v) z (extend U (fetch z i) F v) := by
  obtain ⟨f,hf,hg⟩ := h
  let d := fetch z i
  refine ⟨fuse f d.site,?_,?_⟩
  · exact KernelTower.Projects.comp _
      (pi_prod_projects _ (fun _ : Site N => U.T) (fun _ => hidden v) d.site)
      (KernelTower.Projects.prod _ hf (KernelTower.Projects.refl _ (hidden v)))
  · intro y
    change FinitePath (Site N → U.Ω × Aux v) (L+1) at y
    obtain ⟨hV,hH⟩ := hg (pathMap (fun x j => (x j).1) _ y)
    dsimp only [receive,extend,unaryCost,hostCost]
    simp only [pathFst_fuse,pathSnd_fuse,hV,hH,proj_first,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact ⟨fun _ => trivial,rfl⟩

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
