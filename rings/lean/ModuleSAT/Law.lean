module
public import ModuleSAT.Chance
public import ModuleSAT.Additional
public import ModuleSAT.Pins

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

instance (G : Type) [AddCommGroup G] [Finite G] : Fintype (AddSubgroup G) :=
  letI : Finite (AddSubgroup G) := Finite.of_injective
    (fun U : AddSubgroup G => (U : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

instance (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F] :
    Fintype (G →+ F) :=
  letI : Finite (G →+ F) := Finite.of_injective
    (fun a : G →+ F => (a : G → F)) DFunLike.coe_injective
  Fintype.ofFinite _

set_option linter.deprecated false in
instance (X : Type) [Fintype X] : CompactSpace (Dist X) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ X)

def point (x : X) : Dist X := by
  classical
  exact ⟨fun y => if y = x then 1 else 0,by intro y;by_cases h : y = x <;> simp [h],by simp⟩

@[simp] theorem point_E (x : X) (f : X → ℝ) : (point x).E f = f x := by
  classical
  change (∑ i, (if i = x then (1:ℝ) else 0) * f i) = _
  simp [ite_mul]

theorem point_eq (x y : X) : point x y = mask (y=x) := rfl

def Dist.mix (p : Dist X) (f : X → Dist Y) : Dist Y :=
  ⟨fun y => p.E fun x => f x y,fun _ => p.nonneg fun _ => Dist.nn _ _,by
    rw [← p.sum univ (fun x y => f x y)]
    simp⟩

theorem Dist.mix_E (p : Dist X) (f : X → Dist Y) (g : Y → ℝ) :
    (p.mix f).E g = p.E fun i => (f i).E g := by
  change (∑ j, (p.E fun i => f i j) * g j) = _
  simp only [← Dist.right]
  exact (p.sum univ (fun i j => f i j * g j)).symm

theorem Dist.test (p : Dist X) (i : X) : (p.E fun j => mask (j=i)) = p i := by
  classical
  simp [E,mask,mul_ite]

theorem Dist.comp (p : Dist X) (f : X → Y) (g : Y → Z) :
    (p.image f).image g = p.image (g ∘ f) :=
  Dist.ext_E fun h => by rw [image_E,image_E,image_E];rfl

theorem Dist.positive (p : Dist X) : ∃ i, 0 < p i := by
  by_contra! h
  have he := sum_nonpos (s := univ) (fun i _ => h i)
  rw [p.one] at he
  exact one_pos.not_ge he

theorem Dist.fn_ct {I : Type} [TopologicalSpace I] {p : I → Dist X}
    (h : Continuous p) (x : X) : Continuous fun i => p i x :=
  (continuous_apply x).comp (continuous_subtype_val.comp h)

theorem Dist.exp_ct {I : Type} [TopologicalSpace I] {p : I → Dist X} {f : I → X → ℝ}
    (h : Continuous p) (hf : ∀ x, Continuous fun i => f i x) :
    Continuous fun i => (p i).E (f i) :=
  continuous_finsetSum _ fun x _ => (fn_ct h x).mul (hf x)

theorem Dist.E_ct (f : X → ℝ) : Continuous fun p : Dist X => p.E f :=
  exp_ct continuous_id fun _ => continuous_const

theorem iid_ct (k : ℕ) : Continuous fun p : Dist X => iid p k := by
  apply Continuous.subtype_mk
  exact continuous_pi fun z => continuous_finsetProd _ fun i _ =>
    Dist.fn_ct continuous_id (z i)

end
end ModuleSAT

