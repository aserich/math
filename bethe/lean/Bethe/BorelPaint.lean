module
public import Bethe.PaintAlgebra
public import Bethe.Recovery

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {D : Set ℝ} {P Q : Paint} {A : Finset ℝ} {s : Set ℝ}

def detects (D : Set ℝ) (s : Set ℝ) :=
  ∃ P, Generated D P ∧ ∀ x y, colored P x y → (x ∈ s ↔ y ∈ s)

theorem detects.meas (h : detects D s) : MeasurableSet s := by
  obtain ⟨P,_,he⟩ := h
  have hh : s = P.mark ⁻¹' (P.mark '' s) := by
    ext x
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,h'⟩ => (he _ _ h').mp hy⟩
  rw [hh]
  exact (Set.to_countable _).measurableSet.preimage P.meas

theorem detects.gen (h : detects D s) : Generated D (binary h.meas) := by
  obtain ⟨P,hP,he⟩ := h
  exact hP.coarser fun x y h' => (colored_binary _ _ _).mpr (he x y h')

theorem detects_of_gen (hs : MeasurableSet s) (h : Generated D (binary hs)) :
    detects D s := ⟨_,h,fun _ _ e => (colored_binary _ _ _).mp e⟩

theorem detects.iUnion {U : ℕ → Set ℝ} (h : ∀ i, detects D (U i)) :
    detects D (⋃ i, U i) := by
  let V := fun n => ⋃ i ∈ range n, U i
  have hv (n : ℕ) : detects D (V n) := by
    obtain ⟨Q,hq,he⟩ := Generated.combine (fun i => binary (h i).meas)
      (fun i => (h i).gen) (range n)
    refine ⟨_,hq,fun x y hx => ?_⟩
    simp only [V,Set.mem_iUnion]
    exact exists_congr fun i => exists_congr fun hi =>
      (colored_binary _ _ _).mp (he x y hx i hi)
  have hm := MeasurableSet.iUnion (fun i => (h i).meas)
  refine detects_of_gen hm (.lim _ _ (fun n => (hv n).gen) (fun x => ?_))
  by_cases hx : x ∈ ⋃ i, U i
  · have hh := hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    filter_upwards [eventually_gt_atTop i] with n hn
    have ha : x ∈ V n := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_range.mpr hn,hi⟩⟩
    simp only [binary,ha,hx,ite_true]
  refine Eventually.of_forall fun n => ?_
  have ha : x ∉ V n := fun e => hx (by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp e
    obtain ⟨_,hi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  simp only [binary,ha,hx,ite_false]

@[instance_reducible] def detected (D : Set ℝ) : MeasurableSpace ℝ where
  MeasurableSet' := detects D
  measurableSet_empty := ⟨_,.cuts ∅ (by simp),by simp⟩
  measurableSet_compl s h := by
    obtain ⟨P,hP,he⟩ := h
    exact ⟨P,hP,fun x y e => not_congr (he x y e)⟩
  measurableSet_iUnion _ h := detects.iUnion h

theorem detects_Iio (hd : D.Countable) (a : ℝ) : detects D (Set.Iio a) := by
  choose t ht hl hu using fun n => exists_cut hd (sub_lt_self a (bias_pos n))
  have hg (n : ℕ) : Generated D (binary (s:=Set.Iio (t n)) measurableSet_Iio) := by
    refine (Generated.cuts {t n} (by simpa using ht n)).coarser ?_
    intro x y he
    exact (colored_binary _ _ _).mpr ((same_thresholds _ _ _).mp he _ (mem_singleton_self _))
  refine detects_of_gen measurableSet_Iio (.lim _ _ hg (fun x => ?_))
  by_cases hx : x < a
  · filter_upwards [bias_lim.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hn
    have ha : x < t n := (lt_sub_comm.mp hn).trans (hl n)
    simp [binary,hx,ha]
  refine Eventually.of_forall fun n => ?_
  have ha := (hu n).le.trans (le_of_not_gt hx)
  simp [binary,hx,ha]

theorem detects_all (hd : D.Countable) (hs : MeasurableSet s) : detects D s := by
  have hi : (inferInstance : MeasurableSpace ℝ) ≤ detected D := by
    have he : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
    rw [he,borel_eq_generateFrom_Iio]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨a,rfl⟩
    exact detects_Iio hd a
  exact hi _ hs

theorem generates (hd : D.Countable) (P : Paint) : Generated D P := by
  have hg (n : ℕ) := detects_all hd
    (measurableSet_eq_fun P.meas (measurable_const (a:=n)))
  obtain ⟨Q,hQ,h⟩ := Generated.combine (fun i => binary (hg i).meas) (fun i => (hg i).gen)
    P.small.toFinset
  refine hQ.coarser (fun x y he => ?_)
  exact ((colored_binary _ _ _).mp (h x y he (P.mark y)
    (P.small.mem_toFinset.mpr (Set.mem_range_self _)))).mpr rfl

end
end Bethe.Tree.Ball
