module
public import OddSpin.PartitionLaw
public import OddSpin.FiniteLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Partitions of the active leaves at a given height -/

abbrev Team := Finset ℕ
abbrev Teams := Finset Team

structure Covers (S : Team) (P : Teams) : Prop where
  sub : ∀ A ∈ P, A ⊆ S
  ne : ∀ A ∈ P, A.Nonempty
  all : ∀ i ∈ S, ∃ A ∈ P, i ∈ A
  eq : ∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ A, i ∈ B → A = B

variable {n i j : ℕ} {S A B : Team} {P : Teams} {m u : ℝ} {T : Shape}

lemma Covers.disjoint (h : Covers S P) (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B) :
    Disjoint A B :=
  Finset.disjoint_left.mpr fun i hi hj => hne (h.eq _ ha _ hb i hi hj)

lemma Covers.union (h : Covers S P) : P.biUnion id = S := by
  ext i
  exact Finset.mem_biUnion.trans
    ⟨fun ⟨a,ha,hi⟩ => h.sub a ha hi,h.all i⟩

lemma Covers.sum (h : Covers S P) (f : ℕ → ℝ) :
    ∑ A ∈ P, ∑ i ∈ A, f i = ∑ i ∈ S, f i := by
  rw [← h.union]
  exact (Finset.sum_biUnion (fun _ ha _ hb hne => h.disjoint ha hb hne)).symm

lemma Covers.prod (h : Covers S P) (f : ℕ → ℝ) :
    ∏ A ∈ P, ∏ i ∈ A, f i = ∏ i ∈ S, f i := by
  rw [← h.union]
  exact (Finset.prod_biUnion (fun _ ha _ hb hne => h.disjoint ha hb hne)).symm

lemma Covers.card (h : Covers S P) : (∑ A ∈ P, (A.card:ℝ)) = S.card := by
  simpa using h.sum (fun _ => 1)

def smallSet (n : ℕ) (S : Team) := ∀ i ∈ S, i < n

lemma smallSet.sub (h : smallSet n S) (hA : A ⊆ S) : smallSet n A := fun _ hi => h _ (hA hi)

def cell (T : Shape) (m : ℝ) (S : Team) (i : ℕ) : Team := S.filter fun j => m ≤ T i j
def parts (T : Shape) (m : ℝ) (S : Team) : Teams := S.image (cell T m S)
@[simp] theorem mem_cell : j ∈ cell T m S i ↔ j ∈ S ∧ m ≤ T i j := Finset.mem_filter

lemma self (h : Valid n T) (hm : m ≤ 1) (hi : i ∈ S) (hs : smallSet n S) :
    i ∈ cell T m S i := mem_cell.mpr ⟨hi,hm.trans_eq (h.refl (hs i hi)).symm⟩

lemma same_cell (h : Valid n T) (S : Team) (he : m ≤ T i j) :
    cell T m S i = cell T m S j := by
  ext k
  simp only [mem_cell]
  exact and_congr_right' ⟨h.lift (he.trans_eq (h.comm _ _)),h.lift he⟩

lemma covers (h : Valid n T) (hm : m ≤ 1) (hs : smallSet n S) :
    Covers S (parts T m S) := by
  constructor
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.filter_subset _ _
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨i,self h hm hi hs⟩
  · intro i hi
    exact ⟨_,Finset.mem_image_of_mem (cell T m S) hi,self h hm hi hs⟩
  intro A hA B hB k hi hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
  exact (same_cell h S (mem_cell.mp hi).2).trans (same_cell h S (mem_cell.mp hj).2).symm

lemma part_iff (h : Valid n T) (hm : m ≤ 1) (hs : smallSet n S)
    (hi : i ∈ S) : A ∈ parts T m S ∧ i ∈ A ↔ A = cell T m S i := by
  have h₀ := Finset.mem_image_of_mem (cell T m S) hi
  have h₁ := self h hm hi hs
  exact ⟨fun ⟨hA,ha⟩ => (covers h hm hs).eq _ hA _ h₀ i ha h₁,by rintro rfl; exact ⟨h₀,h₁⟩⟩

lemma parts_single (h : ∀ i ∈ S, ∀ j ∈ S, m ≤ T i j) (hs : S.Nonempty) :
    parts T m S = {S} := by
  have he (i : ℕ) (hi : i ∈ S) : cell T m S i = S := by
    ext j; rw [mem_cell]; exact ⟨And.left,fun hj => ⟨hj,h _ hi j hj⟩⟩
  ext A; simp only [parts,Finset.mem_image,Finset.mem_singleton]
  exact ⟨fun ⟨i,hi,hi'⟩ => hi'.symm.trans (he _ hi),
    fun hh => hs.imp fun i hi => ⟨hi,(he _ hi).trans hh.symm⟩⟩

lemma cell_level {U : Shape} (h : ∀ i ∈ S, ∀ j ∈ S, m ≤ T i j ↔ u ≤ U i j) :
    parts T m S = parts U u S := by
  apply Finset.image_congr
  intro i hi
  ext j
  rw [mem_cell,mem_cell]
  exact and_congr_right (h i hi j)

lemma parts_mem (h : Valid n T) (hA : A ∈ parts T m S) (hi : i ∈ A) (hj : j ∈ A) :
    m ≤ T i j := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
  exact h.lift ((mem_cell.mp hi).2.trans_eq (h.comm _ _)) (mem_cell.mp hj).2


end
end OddSpin.Layer
