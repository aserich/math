module
public import Bethe.SeedLocations

@[expose] public section
namespace Bethe.Tree.SeedSystem
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Reveal Reveal.Schedule
variable {T : Tree} {I A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]

variable (J : SeedSystem T I ν)


variable (v : T.V) (i : ℕ) (hi : i ∈ T.ports v)
include hi

theorem left_info (k : I) :
    J.spin.info ν J.orders v k ≤ (J.edge i).info ν J.orders v k :=
  project_le (R:=J.orders.plan v) ν ((J.edge i).measurable v) (J.spin.measurable v)
    (fun o => o.1.1) (fun z => (J.left v i hi z).symm) k

theorem right_info (k : I) :
    J.spin.info ν J.orders (T.move v i) (J.perm v i k) ≤ (J.edge i).info ν J.orders v k :=
  change_le ν ((J.edge i).measurable v) (J.spin.measurable (T.move v i))
    (fun o => o.1.2) (J.agrees v i hi) (fun z => (J.right v i hi z).symm) k

theorem allocate (k : I) :
    J.spin.part ν J.orders v (J.inside v i) k +
      J.spin.part ν J.orders (T.move v i) (J.inside (T.move v i) (T.back v i)) (J.perm v i k) +
      (J.edge i).part ν J.orders v (J.onEdge v i) k ≤ (J.edge i).info ν J.orders v k := by
  simp only [Output.part,inside,Set.mem_ofPred_eq,ne_eq,J.on_iff v i hi]
  rcases J.point v i hi k with h|h
  · by_cases he : J.place (T.move v i) (J.perm v i k) = some (T.back v i)
    · simp [h,he]
    simpa [h,he] using J.right_info v i hi k
  by_cases he : J.place v k = some i
  · simp [h,he]
  simpa [h,he] using J.left_info v i hi k

theorem edge_count :
    J.arm v i + T.flip J.arm v i + J.bond v i ≤ J.edgeH v i := by
  let a := J.spin.part ν J.orders v (J.inside v i)
  let b := J.spin.part ν J.orders (T.move v i) (J.inside (T.move v i) (T.back v i))
  let d := (J.edge i).part ν J.orders v (J.onEdge v i)
  have ha : Summable a := J.spin.finite_part _ _ _ _
  have hb : Summable (fun k => b (J.perm v i k)) :=
    (J.perm v i).summable_iff.mpr (J.spin.finite_part _ _ _ _)
  have hd : Summable d := (J.edge i).finite_part _ _ _ _
  have he := ((ha.add hb).add hd).tsum_le_tsum (J.allocate v i hi)
    ((J.edge i).summable ν J.orders v)
  change (∑' k, ((a k + b (J.perm v i k)) + d k)) ≤ ∑' k, (J.edge i).info ν J.orders v k at he
  erw [(ha.add hb).tsum_add hd, ha.tsum_add hb,(J.perm v i).tsum_eq b,
    (J.edge i).chain ν J.orders v] at he
  exact he

end
end Bethe.Tree.SeedSystem
