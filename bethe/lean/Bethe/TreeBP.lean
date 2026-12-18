module
public import Bethe.CutTree

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {j : G.V} {S : Finset G.V} {z y : G.Dart}


theorem exact_star (h : G.Forest S) (hF : F ⊆ G.inner S) (T : Finset G.Dart)
    (ht : ∀ y : G.Dart, y ∈ T ↔ G.src y = i ∧ y.1 ∈ F) :
    M.localField F i = M.b i + ∑ y ∈ T, M.receive (M.treeMsg F) y := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    rw [sum_empty,add_zero]
    apply M.local_isolated
    intro f hf hh
    obtain ⟨z,hz,rfl⟩ := touch_port hh
    exact notMem_empty z ((ht z).mpr ⟨hz,hf⟩)
  | insert z T hz ih =>
    obtain ⟨hzs,he⟩ := (ht z).mp (mem_insert_self ..)
    have hi : F.erase z.1 ⊆ G.inner S := Subset.trans (erase_subset ..) hF
    have hn := h.bridge hi (hF he) (notMem_erase _ _) (G.dart_link z)
    have hb := M.bridge_field (G.dart_link z) hn
    rw [insert_erase he,hzs] at hb
    have ha (y : G.Dart) (hy : y ∈ T) := (ht y).mp (mem_insert_of_mem hy)
    have hd (y : G.Dart) (hy : y ∈ T) : y ≠ z := fun hh => hz (hh ▸ hy)
    have ha' : ∀ y : G.Dart, y ∈ T ↔ G.src y = i ∧ y.1 ∈ F.erase z.1 := by
      intro y
      constructor
      · intro hy
        obtain ⟨hy0,hy1⟩ := ha y hy
        exact ⟨hy0,mem_erase.mpr ⟨same_port h (hF he) (hy0.trans hzs.symm) (hd y hy),hy1⟩⟩
      rintro ⟨hy0,hy1⟩
      have hm := (ht y).mpr ⟨hy0,mem_of_mem_erase hy1⟩
      exact (mem_insert.mp hm).resolve_left (fun h' => (mem_erase.mp hy1).1 (congrArg Prod.fst h'))
    have heq : (∑ y ∈ T, M.receive (M.treeMsg (F.erase z.1)) y) =
        ∑ y ∈ T, M.receive (M.treeMsg F) y :=
      sum_congr rfl (fun y hy => M.neighbor_fixed h hF he (ha y hy).2
        (hzs.trans (ha y hy).1.symm) (hd y hy).symm)
    have hv : M.receive (M.treeMsg F) z = g M.c (M.w z.1) (M.localField (F.erase z.1) (G.dst z)) := by
      rw [receive,treeMsg,fst_rev,src_rev]
    rw [hb,ih hi ha',heq,sum_insert hz,hv];ring

theorem tree_root (h : G.Forest S) (hi : ∀ y ∈ G.ports i, y.1 ∈ G.inner S) :
    M.localField (G.inner S) i = M.strength (M.treeMsg (G.inner S)) i :=
  M.exact_star h (Subset.refl _) (G.ports i) (fun y =>
    ⟨fun h' => ⟨mem_ports.mp h',hi y h'⟩,fun h' => mem_ports.mpr h'.1⟩)

theorem tree_step (h : G.Forest S) (hi : ∀ y ∈ G.ports (G.src z), y.1 ∈ G.inner S) :
    M.treeMsg (G.inner S) z = M.update (M.treeMsg (G.inner S)) z := by
  let F := G.inner S
  have he := hi z (self_port z)
  have ha (y : G.Dart) (hy : y ∈ G.children z) :=
    hi y (mem_ports.mpr (mem_children.mp hy).2)
  have hT (y : G.Dart) : y ∈ G.children z ↔ G.src y = G.src z ∧ y.1 ∈ F.erase z.1 := by
    constructor
    · intro hy
      exact ⟨(mem_children.mp hy).2,mem_erase.mpr ⟨child_edge hy (h.simple he),ha y hy⟩⟩
    rintro ⟨a,b⟩
    exact mem_children.mpr ⟨fun heq => (mem_erase.mp b).1 (congrArg Prod.fst heq),a⟩
  unfold treeMsg update
  rw [M.exact_star h (erase_subset _ _) _ hT]
  refine congrArg _ (sum_congr rfl ?_)
  intro y hy
  exact M.neighbor_fixed h (Subset.refl _) he (ha y hy)
    (mem_children.mp hy).2.symm (mem_children.mp hy).1.symm

theorem inner_ports {o : G.V} {r R : ℕ} (hi : G.close o r i) (hr : r < R) :
    ∀ y ∈ G.ports i, y.1 ∈ G.inner (G.ball o R) := by
  intro y hy
  rw [← mem_ports.mp hy] at hi
  exact (G.dart_link y).inner (mem_ball.mpr (hi.mono hr.le))
    (mem_ball.mpr ((hi.hop ⟨_,G.dart_link y⟩).mono hr))

end
end Bethe.Model
