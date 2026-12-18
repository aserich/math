module
public import Bethe.Configuration

@[expose] public section
namespace Bethe.CM.Config.Wire
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

open Graph
variable {C : Config} (σ : C.Wire)

/-- The port numbering of the unrolled finite graph need not be the
numbering at the site in the configuration model. -/
def port (s : C.Stub) := number (A:=σ.graph.Dart) (σ.put.symm s)

theorem port_inj : Function.Injective σ.port :=
  number_inj.comp σ.put.symm.injective

theorem port_mem (s : C.Stub) : σ.port s ∈ σ.graph.portSet s.1 := by
  exact (σ.graph.num_port _ _).mpr (σ.src_stub s)

theorem port_step (s : C.Stub) :
    σ.graph.stepTo s.1 (σ.port s) = (σ.mate s).1 := by
  exact (σ.graph.stepTo_num _ _).trans (σ.dst_stub s)

theorem port_weight (M : Model σ.graph) (s : C.Stub) : M.portWeight (σ.port s) = M.w (σ.edge s) :=
  M.portWeight_num _

theorem port_all {v : C.V} {i : ℕ} (hi : i ∈ σ.graph.portSet v) :
    ∃ j : Fin (C.deg v), σ.port ⟨v,j⟩ = i := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  have he : (σ.put z).1 = v := (σ.src z).symm.trans (mem_ports.mp hz)
  subst v
  exact ⟨(σ.put z).2,congrArg (number (A:=σ.graph.Dart)) (σ.put.symm_apply_apply z)⟩

def ports (v : C.V) : Fin (C.deg v) ≃ ↥(σ.graph.portSet v) :=
  Equiv.ofBijective (fun j => ⟨σ.port ⟨v,j⟩,σ.port_mem ⟨v,j⟩⟩) (by
    constructor
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj (σ.port_inj (congrArg Subtype.val h))).2
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := σ.port_all hi
      exact ⟨j,Subtype.ext hj⟩)

theorem degree (v : C.V) : σ.graph.degree v = C.deg v := by
  have he := Fintype.card_congr (σ.ports v)
  rw [Fintype.card_fin,Fintype.card_coe,portSet,card_image_of_injective _ number_inj,
    Graph.port_card] at he
  exact he.symm

theorem mean (M : Model σ.graph) : M.unroll.degreeMean = C.average := by
  unfold Tree.degreeMean
  rw [M.unroll_integral (fun v => (M.unroll.degree v:ℝ)),average,C.total_sum]
  simp only [M.unroll_degree,σ.degree]

end
end Bethe.CM.Config.Wire
