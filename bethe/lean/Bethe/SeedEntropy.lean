module
public import Bethe.SeedVertex
public import Bethe.SeedEdge

@[expose] public section
namespace Bethe.Tree.SeedSystem
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Reveal Reveal.Schedule
variable {T : Tree} {I A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]

variable (J : SeedSystem T I ν)


def H :=
  (∫ v, T.star J.edgeH v ∂T.μ) / 2 -
  (∫ v, ((T.degree v : ℝ)-1) * J.nodeH v ∂T.μ)

def earned :=
  (∫ v, J.vertex v ∂T.μ) + (∫ v, T.star J.bond v ∂T.μ) / 2

theorem pointwise (v : T.V) :
    T.star J.arm v + T.star (T.flip J.arm) v + T.star J.bond v ≤ T.star J.edgeH v := by
  unfold Tree.star
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum (J.edge_count v)

variable [Countable I]
theorem vertex_int : Integrable J.vertex T.μ :=
  int_bound J.vertex_m (L:=Fintype.card Bool) fun v => J.spin.charge_abs ν J.orders v _

omit [Countable I] in
theorem arm_abs (v : T.V) (i : ℕ) : |J.arm v i| ≤ Fintype.card Bool :=
  J.spin.charge_abs ν J.orders _ _

theorem arm_int (hf : T.FiniteMean) : Integrable (T.star J.arm) T.μ :=
  T.star_int hf J.arm_m (fun v i _ => J.arm_abs v i)

theorem bond_int (hf : T.FiniteMean) : Integrable (T.star J.bond) T.μ :=
  T.star_int hf J.bond_m (L:=Fintype.card Obs)
    (fun v i _ => (J.edge i).charge_abs ν J.orders v _)

omit [Countable I] in
theorem edge_int (hf : T.FiniteMean) : Integrable (T.star J.edgeH) T.μ :=
  T.star_int hf J.edge_m (L:=Fintype.card Obs) fun v i _ =>
    (abs_of_nonneg ((J.edge i).entropy_nn ν v)).trans_le ((J.edge i).entropy_le ν v)

theorem node_integral (hf : T.FiniteMean) :
    (∫ v, ((T.degree v:ℝ)-1) * J.nodeH v ∂T.μ) =
      (∫ v, T.star J.arm v ∂T.μ) - ∫ v, J.vertex v ∂T.μ := by
  rw [← integral_sub (J.arm_int hf) J.vertex_int]
  exact integral_congr_ae (Eventually.of_forall fun v => by simp only [J.vertex_count,add_sub_cancel_right])

/-- Lemma 3. Count every vertex and edge seed separately. The direction
accounting uses only one application of mass transport across a port. -/
theorem seed_bound (hf : T.FiniteMean) : J.earned ≤ J.H := by
  have ha := J.arm_int hf
  have hb : Integrable (T.star (T.flip J.arm)) T.μ :=
    T.star_int hf (T.mflip J.arm_m) fun v i _ => J.arm_abs (T.move v i) (T.back v i)
  have he := integral_mono ((ha.add hb).add (J.bond_int hf)) (J.edge_int hf) J.pointwise
  have hm := T.transport hf J.arm J.arm_m (fun v i _ => J.arm_abs v i)
  simp only [Pi.add_apply] at he
  have hab : Integrable (fun v => T.star J.arm v + T.star (T.flip J.arm) v) T.μ := ha.add hb
  rw [integral_add hab (J.bond_int hf),integral_add ha hb,← hm] at he
  rw [earned,H,J.node_integral hf]
  linarith

end
end Bethe.Tree.SeedSystem
