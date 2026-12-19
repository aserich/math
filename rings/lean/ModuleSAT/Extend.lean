module
public import ModuleSAT.Lower

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

def tailMap : Config G (n+1) →+ Config G n where
  toFun x i := x i.succ
  map_zero' := rfl
  map_add' _ _ := rfl

def zeroMap : Config G n →+ Config G (n+1) where
  toFun x := Fin.cons 0 x
  map_zero' := by funext i;cases i using Fin.cases <;> simp
  map_add' x y := by funext i;cases i using Fin.cases <;> simp

def down (K : Kernel G (n+1)) := K.map tailMap
def frozen (K : Kernel G (n+1)) := K.comap zeroMap
def root (K : Kernel G (n+1)) := proj K 0
def widen (L : Kernel G n) : Kernel G (n+1) := L.comap tailMap

section
omit [Finite G]

@[simp] theorem tailMap_val (x : Config G (n+1)) (i : Fin n) : tailMap x i = x i.succ := rfl
@[simp] theorem zeroMap_succ (x : Config G n) (i : Fin n) : zeroMap x i.succ = x i := by
  simp [zeroMap]
@[simp] theorem zeroMap_first (x : Config G n) : zeroMap x 0 = 0 := by simp [zeroMap]
@[simp] theorem tail_zero (x : Config G n) : tailMap (zeroMap x) = x := by ext; simp

theorem frozen_le (K : Kernel G (n+1)) : frozen K ≤ down K :=
  fun x hx => AddSubgroup.mem_map.mpr ⟨zeroMap x,hx,tail_zero x⟩

theorem frozen_mono (h : K ≤ K') : frozen K ≤ frozen K' := fun _ hx => h hx

theorem down_mono (h : K ≤ K') : down K ≤ down K' := AddSubgroup.map_mono h

theorem frozen_image (K : Kernel G (n+1)) :
    (frozen K).map zeroMap = K ⊓ (coord 0).ker := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact ⟨hy,AddMonoidHom.mem_ker.mpr (zeroMap_first y)⟩
  rintro ⟨hx,hy⟩
  have he : zeroMap (tailMap x) = x := by
    funext j
    cases j using Fin.cases
    · exact (zeroMap_first _).trans (AddMonoidHom.mem_ker.mp hy).symm
    simp
  refine AddSubgroup.mem_map.mpr ⟨tailMap x,?_,he⟩
  change zeroMap (tailMap x) ∈ K
  rwa [he]

theorem down_cut (K : Kernel G (n+1)) (L : Kernel G n) :
    down (K ⊓ widen L) = down K ⊓ L := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,⟨hy,hz⟩,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact ⟨AddSubgroup.mem_map.mpr ⟨y,hy,rfl⟩,hz⟩
  rintro ⟨hx,hz⟩
  obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
  exact AddSubgroup.mem_map.mpr ⟨y,⟨hy,hz⟩,rfl⟩

theorem frozen_cut (K : Kernel G (n+1)) (L : Kernel G n) :
    frozen (K ⊓ widen L) = frozen K ⊓ L := by
  ext
  simp [frozen,widen,AddSubgroup.mem_comap]

@[simp] theorem frozen_widen (L : Kernel G n) : frozen (widen L) = L := by
  ext
  simp [frozen,widen,AddSubgroup.mem_comap]

@[simp] theorem down_widen (L : Kernel G n) : down (widen L) = L := by
  apply le_antisymm _ (by simpa only [frozen_widen] using frozen_le (widen L))
  exact AddSubgroup.map_le_iff_le_comap.mpr le_rfl

@[simp] theorem root_widen (L : Kernel G n) : root (widen L) = ⊤ := by
  apply top_unique
  intro x _
  refine AddSubgroup.mem_map.mpr ⟨Fin.cons x (0 : Config G n),?_,by simp [coord]⟩
  change tailMap (Fin.cons x (0 : Config G n)) ∈ L
  have he : tailMap (Fin.cons x (0 : Config G n)) = (0 : Config G n) := by ext; simp
  rw [he];exact L.zero_mem

theorem down_proj (K : Kernel G (n+1)) (p : Fin n) :
    proj (down K) p = proj K p.succ := by
  rw [proj,down,AddSubgroup.map_map]
  rfl

@[simp] theorem widen_top : widen (⊤ : Kernel G n) = ⊤ := by ext; simp [widen]
theorem widen_inf (L M : Kernel G n) : widen (L ⊓ M) = widen L ⊓ widen M :=
  AddSubgroup.comap_inf _ _ _

end

theorem frozen_size (K : Kernel G (n+1)) :
    hsize K = hsize (frozen K) + hsize (root K) := by
  have hi : Function.Injective (zeroMap : Config G n →+ Config G (n+1)) :=
    Function.LeftInverse.injective (g := tailMap) tail_zero
  have hm : hsize ((frozen K).map zeroMap) = hsize (frozen K) := by
    unfold hsize
    rw [AddSubgroup.card_map_of_injective hi]
  rw [frozen_image] at hm
  rw [root,proj,image_cost,cost,hm]
  ring

theorem down_cost (K : Kernel G (n+1)) (L : Kernel G n) :
    cost (down K) L = cost K (widen L) := by
  rw [widen,← slice_cost,sup_cost];rfl

theorem root_gap (K : Kernel G (n+1)) (L : Kernel G n) :
    cost (down K) L - cost (frozen K) L = hsize (root K) - hsize (root (K ⊓ widen L)) := by
  rw [down_cost,cost,cost,frozen_size K,frozen_size (K ⊓ widen L),frozen_cut]
  ring

end
end ModuleSAT

