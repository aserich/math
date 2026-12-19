module
public import ModuleSAT.QuotientLoss

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

def Shared (w : Marks G F k) (K : AddSubgroup G) (J : AddSubgroup F) :=
  ∀ a, 0 < w a → ∀ i, K.map (a i) = J

theorem Common.shared (hc : Common p K J) (k : ℕ) : Shared (iid p k) K J :=
  fun _ ha i => hc _ (iid_positive.mp ha i)

section
omit [Finite G] [Finite F]

open scoped Classical in
def inside (K : AddSubgroup G) (J : AddSubgroup F) (α : G →+ F) : K →+ J :=
  if h : K.map α ≤ J then
    (α.comp K.subtype).codRestrict J (fun x => h (AddSubgroup.mem_map.mpr ⟨x,x.property,rfl⟩))
  else 0

theorem inside_apply (h : K.map α = J) (u : K) :
    J.subtype (inside K J α u) = α u := by rw [inside,dite_eq_left h.le];rfl

theorem inside_onto (h : K.map α = J) : Function.Surjective (inside K J α) := by
  intro x
  have hx : (x : F) ∈ K.map α := h.symm ▸ x.property
  obtain ⟨u,hu,he⟩ := AddSubgroup.mem_map.mp hx
  refine ⟨⟨u,hu⟩,J.subtype_injective ?_⟩
  rw [inside_apply h];exact he

def insideRow (K : AddSubgroup G) (J : AddSubgroup F) (r : Row G F k n) : Row K J k n :=
  (inside K J ∘ r.1,r.2)

def unpack (J : AddSubgroup F) (m : ℕ) : Config J m →+ Config F m where
  toFun x := J.subtype ∘ x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem unpack_top (J : AddSubgroup F) (m : ℕ) :
    (⊤ : Kernel J m).map (unpack J m) = box (Fin m) J := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,_,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact mem_box.mpr fun i => (u i).property
  intro hx
  exact AddSubgroup.mem_map.mpr ⟨fun i => ⟨x i,mem_box.mp hx i⟩,trivial,rfl⟩

theorem inside_range {Z : Batch G F k n m} (h : Onto (fun e => (Z e).1) K J) :
    (mat (insideRow K J ∘ Z)).range ≤ (mat Z).range.comap (unpack J m) := by
  intro y hy
  obtain ⟨x,rfl⟩ := AddMonoidHom.mem_range.mp hy
  rw [AddSubgroup.mem_comap]
  refine AddMonoidHom.mem_range.mpr ⟨unpack K n x,?_⟩
  funext e
  change (∑ i, (Z e).1 i (x ((Z e).2 i))) =
    J.subtype (∑ i, inside K J ((Z e).1 i) (x ((Z e).2 i)))
  rw [map_sum]
  exact sum_congr rfl fun i _ => (inside_apply (h e i) _).symm

end

theorem inside_deficit {Z : Batch G F k n m} (h : Onto (fun e => (Z e).1) K J)
    (hh : H ≤ J) : deficit H Z ≤ deficit ⊤ (insideRow K J ∘ Z) := by
  rw [deficit_cost,deficit_cost]
  refine le_trans (cost_mono (show box (Fin m) H ≤ box (Fin m) J from fun _ hx =>
    mem_box.mpr fun i => hh (mem_box.mp hx i)) _) ?_
  rw [← unpack_top,← sup_cost,slice_cost,show box (Fin m) (⊤ : AddSubgroup J) = ⊤ by
    ext; simp]
  exact cost_anti _ (inside_range h)

end
end ModuleSAT

