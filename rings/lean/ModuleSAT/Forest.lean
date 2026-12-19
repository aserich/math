module
public import ModuleSAT.First

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}

def treeSize (k j : ℕ) := (k-1)*j + 1

def slots (B : Instance G F k n m) (r : Fin m) := (B r).1.2
def ends (B : Instance G F k n m) (r : Fin m) := univ.image (slots B r)
def verts (B : Instance G F k n m) (S : Finset (Fin m)) := S.biUnion (ends B)
def lawful (p : Dist (G →+ F)) (q : Dist F) (B : Instance G F k n m) (S : Finset (Fin m)) :=
  ∀ r ∈ S, 0 < iid p k (B r).1.1 ∧ 0 < q (B r).2
def solves (x : Fin n → G) (B : Instance G F k n m) (S : Finset (Fin m)) :=
  ∀ r ∈ S, satisfies x (B r)
def solvable (B : Instance G F k n m) (S : Finset (Fin m)) := ∃ x, solves x B S
def minimal (B : Instance G F k n m) (S : Finset (Fin m)) :=
  ¬solvable B S ∧ ∀ T, T ⊂ S → solvable B T
def forest (B : Instance G F k n m) (S : Finset (Fin m)) :=
  ∀ T, T ⊆ S → T.Nonempty → treeSize k T.card ≤ (verts B T).card

section
omit [Fintype F] [Fintype G]

theorem mem_ends {v} : v ∈ ends B r ↔ ∃ j, slots B r j = v := by
  simp [ends]

theorem mem_verts {v} : v ∈ verts B S ↔ ∃ r ∈ S, ∃ j, slots B r j = v := by
  simp only [verts,mem_biUnion,mem_ends]

theorem slot_end (B : Instance G F k n m) (hr : r ∈ S) (i : Fin k) :
    slots B r i ∈ verts B S := mem_verts.mpr ⟨r,hr,i,rfl⟩

theorem verts_mono (B : Instance G F k n m) (h : T ⊆ S) : verts B T ⊆ verts B S := by
  intro v hv
  obtain ⟨r,hr,j,hj⟩ := mem_verts.mp hv
  exact mem_verts.mpr ⟨r,h hr,j,hj⟩

theorem verts_eq (h : ∀ r ∈ S, slots A r = slots B r) : verts A S = verts B S := by
  ext i
  simp only [mem_verts]
  exact exists_congr fun r => and_congr_right (fun hr => by rw [h _ hr])

@[simp] theorem verts_empty (B : Instance G F k n m) : verts B ∅ = ∅ := by simp [verts]

@[simp] theorem verts_singleton (B : Instance G F k n m) (r : Fin m) :
    verts B {r} = ends B r := by simp [verts]

theorem ends_bound (B : Instance G F k n m) (r : Fin m) : (ends B r).card ≤ k :=
  card_image_le.trans (by simp)

theorem verts_bound (B : Instance G F k n m) (S : Finset (Fin m)) :
    (verts B S).card ≤ S.card * k :=
  card_biUnion_le_card_mul S (ends B) k fun _ _ => ends_bound _ _

theorem forest.sub (h : forest B S) (ht : T ⊆ S) : forest B T :=
  fun _ hu => h _ (hu.trans ht)

theorem forest.injective (h : forest B S) (hr : r ∈ S) :
    Function.Injective (slots B r) := by
  have he := h {r} (singleton_subset_iff.mpr hr) (singleton_nonempty r)
  rw [card_singleton,verts_singleton,treeSize,Nat.mul_one] at he
  rw [← Set.injOn_univ,← coe_univ,← card_image_iff,card_univ,Fintype.card_fin]
  unfold ends at he
  exact le_antisymm (ends_bound _ _) (by omega)

theorem solve_local {x y : Fin n → G} (h : solves x B S)
    (hy : ∀ i ∈ verts B S, y i = x i) : solves y B S := by
  intro r hr
  refine Eq.trans ?_ (h r hr)
  change ∑ j, (B r).1.1 j (y (slots B r j)) = ∑ j, (B r).1.1 j (x (slots B r j))
  exact sum_congr rfl fun j _ => congrArg _ (hy _ (slot_end B hr j))

@[simp] theorem solvable_empty (B : Instance G F k n m) : solvable B ∅ :=
  ⟨0,fun _ h => (notMem_empty _ h).elim⟩

theorem minimal.ne (h : minimal B S) : S.Nonempty :=
  nonempty_iff_ne_empty.mpr fun he => h.1 (he.symm ▸ solvable_empty B)

theorem solvable_univ (B : Instance G F k n m) : solvable B univ ↔ sat B := by
  simp [sat,solvable,solves]
end

end
end ModuleSAT

