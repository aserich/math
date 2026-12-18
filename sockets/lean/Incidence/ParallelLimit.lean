import Incidence.ParallelValue
import Incidence.MultiEdge
open Real Finset Filter Topology MeasureTheory Sockets Selection OnePool
noncomputable section
namespace Codes.Parallel
open Codes.BEC Codes.MET Codes.Density Codes.Density.Stability
variable {x : MET.State 3} {L : Rate Bool} {b : ℝ}


open Codes.Compare

/-- Two distinct parallel incidences, arbitrary output law on the observed bit. -/
theorem limit (hb : 2 ≤ b) (hl : Approximable L b) (hh : 0 < remaining fair L) :
    Tendsto (fun n => (graph bitAt checkAt id (signal L)).posteriorEntropy n / log 2)
      atTop (𝓝 ((remaining fair L / log 2) / 2)) := by
  have ha (i) : Approximable (signal L i) b := by
    unfold signal
    split
    · exact atomic (blank (by linarith))
    · exact hl
  obtain ⟨z,⟨⟨x,hx,rfl⟩,_⟩,he,_⟩ := formula bitAt checkAt id (signal L) hb ha
  rwa [parallel hl.1 hh hx] at he

end Codes.Parallel
