module
public import Bethe.GWMessage

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {F : B.H → ℝ} {x : B.V → ℝ}

theorem reverse_recursion {F : B.H → ℝ}
    (hu : B.tree.Solves c B.tree.b (B.outgoing F)) :
    F =ᵐ[B.ν] B.rule F c := by
  have he := B.to_edges (P:=fun v i => B.outgoing F v i =
    B.tree.update c B.tree.b (B.outgoing F) v i) hu.eqn
  filter_upwards [Measure.ae_ae_of_ae_prod he] with h hh
  obtain ⟨⟨e,g⟩,hy⟩ := hh.exists
  have hz : F (B.own (B.attach h e g) (B.port h)) =
      B.rule F c (B.own (B.attach h e g) (B.port h)) :=
    hy.trans (B.update_at F (B.port_in h e g) c)
  rwa [own_attach] at hz

theorem maximizing_process (hc : 0 < c) :
    ∃ F : B.H → ℝ, B.Process F c ∧ B.tree.BP c (B.tree.selector c) (B.outgoing F) := by
  obtain ⟨F,hm,hn,he⟩ := B.one_side hc
  have hb : B.tree.BP c (B.tree.selector c) (B.actual c) :=
    (selector_greatest hc B.bounded).bp hc B.bounded
  have hv : ∀ᵐ v ∂B.vertices, ∀ i ∈ B.tree.ports v, B.actual c v i = B.outgoing F v i := by
    filter_upwards [B.to_vertices he] with v hv i hi
    have hh := hv i hi
    change B.actual c (B.attach (B.own v i) (v.2 i).1 (v.2 i).2) (B.port (B.own v i)) = _ at hh
    rw [B.attach_own (mem_range.mp hi),port_own] at hh
    exact hh
  have hr : ∀ᵐ v ∂B.vertices, ∀ i ∈ B.tree.ports v,
      B.tree.receive c (B.actual c) v i = B.tree.receive c (B.outgoing F) v i := by
    filter_upwards [B.tree.ae_move hv] with v h i hi
    exact congrArg (g c _) (h i hi _ (B.tree.incidence v i hi))
  have hs : B.tree.Solves c B.tree.b (B.outgoing F) := by
    refine ⟨fun i => hm.comp (B.mown i),?_⟩
    filter_upwards [hv,hr,hb.solved.eqn] with v h k l i hi
    rw [← h i hi,l i hi,Tree.update,Tree.update]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => k j (mem_erase.mp hj).2)
  refine ⟨F,⟨hm,hn,B.reverse_recursion hs⟩,hs,Eventually.of_forall
    (fun v i _ => hn (B.own v i)),?_⟩
  filter_upwards [hb.root,hr] with v h k
  exact h.trans (congrArg (spin c) (congrArg (_ + ·) (B.tree.star_eq k)))

variable {B}

theorem Process.admissible (h : B.Process F c) (hc : 0 < c) :
    ∃ x : B.V → ℝ, B.tree.Trial c x ∧ B.tree.BP c x (B.outgoing F) := by
  refine ⟨fun v => spin c (B.tree.total c B.tree.b (B.outgoing F) v),⟨?_,?_⟩,
    h.solves,Eventually.of_forall (fun v i _ => h.nn _),Eventually.of_forall fun _ => rfl⟩
  · have hm := h.solves.meas.total c B.tree.mb
    exact hm.exp.div (hm.exp.add measurable_const)
  intro v
  exact spin_allowed hc (add_nonneg (B.tree.hb _) (sum_nonneg (fun i _ =>
    g_nn hc (B.tree.hw _ _) (h.nn _))))

end
end Bethe.GW.Branch
