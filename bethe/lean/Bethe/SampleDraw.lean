module
public import Bethe.TracePattern
public import Bethe.Drawing

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

namespace Config.Wire
variable {C : Config} (σ : C.Wire)

theorem port_back (s : C.Stub) : σ.graph.stepBack s.1 (σ.port s) = σ.port (σ.mate s) := by
  rw [port,σ.graph.stepBack_num,port,mate,σ.put.symm_apply_apply]
  rfl

end Config.Wire

namespace Layout
variable {r : ℕ} {A : Pattern r} {C : Config} (X : Layout A C) {W c : ℝ} {D : Data W} {P : Paint}

variable {z : C.Pair W}

def ports (σ : C.Wire) (v : A.Node) :
    Fin (A.deg v) ≃ ↥(σ.graph.portSet (X.loc v)) :=
  (finCongr (X.degree v).symm).trans (σ.ports (X.loc v))

def draw (hc : 0 < c) (hz : z ∈ X.event P W) :
    A.Drawing P (C.model hc z.1).unroll where
  vertex := X.loc
  ports := X.ports z.1.1
  field := X.field_eq hz
  step e := by
    change z.1.1.graph.stepTo (X.request.a e).1 (z.1.1.port (X.request.a e)) = _
    rw [z.1.1.port_step,hz.1 e]
    rfl
  reverse e := by
    change z.1.1.graph.stepBack (X.request.a e).1 (z.1.1.port (X.request.a e)) = _
    rw [z.1.1.port_back,hz.1 e]
    rfl
  bond e := by
    change P.mark ((C.model hc z.1).portWeight (z.1.1.port (X.request.a e))) = _
    rw [z.1.1.port_weight (C.model hc z.1)]
    exact X.weight_eq hz e

end Layout
end
end Bethe.CM
