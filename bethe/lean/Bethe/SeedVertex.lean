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


theorem arm_count (v : T.V) (k : I) (a : ℝ) :
    (∑ i ∈ T.ports v, if k ∈ J.inside v i then a else 0) =
      (T.degree v - (1:ℝ)) * a + if k ∈ J.here v then a else 0 := by
  cases h : J.place v k with
  | none => simp [inside,here,h,degree]; ring
  | some i =>
    have he (j : ℕ) : (if k ∈ J.inside v j then a else 0) =
        a - (if i = j then a else 0) := by
      by_cases hj : i = j <;> simp [inside,h,hj]
    simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left (J.valid _ _ _ h)]
    simp [degree,here,h]
    ring

theorem vertex_count (v : T.V) :
    T.star J.arm v = ((T.degree v : ℝ)-1) * J.nodeH v + J.vertex v := by
  obtain ⟨s,h⟩ := J.spin.supported ν J.orders v
  have he : J.nodeH v = ∑ i ∈ s, J.spin.info ν J.orders v i :=
    (J.spin.chain ν J.orders v).symm.trans (tsum_eq_sum h)
  rw [Tree.star,he,Finset.mul_sum,vertex,J.spin.charge_sum ν J.orders v _ h,← sum_add_distrib]
  simp only [arm,J.spin.charge_sum ν J.orders v _ h]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => J.arm_count v k _

end
end Bethe.Tree.SeedSystem
