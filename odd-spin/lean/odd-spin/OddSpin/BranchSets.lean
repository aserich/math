module
public import OddSpin.Cohorts

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Restrictions and additions of a leaf -/

variable {n i j : ℕ} {S A B : Team} {m u : ℝ} {T U : Shape}

def group (n : ℕ) (T : Shape) (u : ℝ) (S : Team) :=
  S ∈ parts T u (Finset.range n)

lemma group_sub (hs : group n T u S) : smallSet n S := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_range.mp (mem_cell.mp hj).1

lemma range_small (n : ℕ) : smallSet n (Finset.range n) := by
  intro _ h
  exact Finset.mem_range.mp h

lemma group_root (h : Valid n T) (hn : 0<n) : group n T 0 (Finset.range n) := by
  unfold group
  rw [parts_single (fun i _ j _ => h.nn i j) ⟨0,Finset.mem_range.mpr hn⟩]
  exact Finset.mem_singleton_self _

lemma part_in (h : Valid n T) (hs : group n T u S) (hu : u ≤ m)
    (hi : i ∈ S) : cell T m S i = cell T m (Finset.range n) i := by
  have h' := group_sub hs
  ext j
  simp only [mem_cell,Finset.mem_range]
  refine ⟨fun hj => ⟨h' _ hj.1,hj.2⟩, fun hj => ⟨?_,hj.2⟩⟩
  obtain ⟨l,_,he⟩ := Finset.mem_image.mp hs
  rw [← he] at hi ⊢
  exact mem_cell.mpr ⟨Finset.mem_range.mpr hj.1,h.lift (mem_cell.mp hi).2 (hu.trans hj.2)⟩

lemma child_group (h : Valid n T) (hs : group n T u S) (hu : u ≤ m)
    (ha : A ∈ parts T m S) : group n T m A := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  rw [part_in h hs hu hi]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (group_sub hs i hi))

lemma image_cell {σ : ℕ → ℕ} (he : ∀ i ∈ S, ∀ j ∈ S, m ≤ T i j ↔ u ≤ U (σ i) (σ j))
    (hi : i ∈ S) :
    (cell T m S i).image σ = cell U u (S.image σ) (σ i) := by
  ext k
  rw [mem_cell]
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,b⟩ := mem_cell.mp hj
    exact ⟨Finset.mem_image_of_mem _ a,(he i hi j a).mp b⟩
  · rintro ⟨h,h'⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,mem_cell.mpr ⟨hj,(he i hi j hj).mpr h'⟩,rfl⟩

lemma image_parts {σ : ℕ → ℕ} (he : ∀ i ∈ S, ∀ j ∈ S, m ≤ T i j ↔ u ≤ U (σ i) (σ j)) :
    (parts T m S).image (Finset.image σ) = parts U u (S.image σ) := by
  unfold parts
  rw [Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  exact fun _ hi => image_cell he hi

lemma inj_parts {σ : ℕ → ℕ} (h : Set.InjOn σ S) :
    Set.InjOn (Finset.image σ) (parts T m S) := by
  have hx {A : Team} (hA : A ∈ parts T m S) : A ⊆ S := by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.filter_subset _ _
  intro A ha B hb he
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (he ▸ Finset.mem_image_of_mem σ hi : σ i ∈ B.image σ)
    exact h (hx hb hj) (hx ha hi) eq ▸ hj
  · intro hi
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_image_of_mem σ hi : σ i ∈ A.image σ)
    exact h (hx ha hj) (hx hb hi) eq ▸ hj

lemma part_sub {A : Team} (ha : A ∈ parts T m S) : A ⊆ S := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.filter_subset _ _

def joins (n : ℕ) (U : Shape) (m : ℝ) (A : Team) : Prop :=
  ∃ i ∈ A, m ≤ U n i

lemma joins_one (h : Valid (n+1) U) (ha : group n T m A) (he : Agrees n T U)
    (hi : i ∈ A) : joins n U m A ↔ m ≤ U n i := by
  refine ⟨?_,fun hh => ⟨i,hi,hh⟩⟩
  rintro ⟨j,hj,hj'⟩
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
  rw [Finset.mem_range] at hl
  obtain ⟨hj,hh⟩ := mem_cell.mp hj
  obtain ⟨hi,hi'⟩ := mem_cell.mp hi
  rw [he _ hl _ (Finset.mem_range.mp hj)] at hh
  rw [he _ hl _ (Finset.mem_range.mp hi)] at hi'
  exact h.lift (h.lift hj' (hh.trans_eq (h.comm _ _))) hi'

lemma joins_meas (n : ℕ) (m : ℝ) (A : Team) :
    MeasurableSet {U : Shape | joins n U m A} := by
  simp only [joins,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases h : i ∈ A
  · simp only [h,true_and]; exact measurableSet_le measurable_const (by fun_prop)
  simp [h]

lemma fresh_group (h : Valid n T) (hm : m ∈ Set.Icc (0:ℝ) 1) (ha : group n T m A) :
    fresh n T (fun U => yes (joins n U m A)) = A.card - m := by
  obtain ⟨i,hi⟩ := (covers h hm.2 (range_small n)).ne A ha
  have hs := group_sub ha
  have hp : A = cell T m (Finset.range n) i :=
    (part_iff h hm.2 (range_small n) (Finset.mem_range.mpr (hs i hi))).mp ⟨ha,hi⟩
  rw [fresh_congr (g:=fun U => yes (m ≤ U n i))
    (fun j _ t ht => congrArg yes (propext
      (joins_one (h.add_valid j ht) ha (add_agrees le_rfl) hi))),
    fresh_ball h (hs i hi) hm,ball,hp]
  have hc (l : ℕ) : yes (m ≤ T l i) = if m ≤ T i l then (1:ℝ) else 0 := by
    rw [h.comm]; rfl
  simp [hc,cell]


end
end OddSpin.Layer
