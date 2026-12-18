import OnePool.Direct
import OnePool.ListUnits
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

namespace Repeated
variable {d m k : ℕ} [NeZero d] [NeZero k] (v : Fin k → Fin d) (w : Fin k → Fin m)
  {Y : Type} [MeasurableSpace Y]
variable (U : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (U i x)]

/-- Bounds for the divergence in bits per copy of the full lists. -/
theorem bounds (hs : ∀ i, Sym (U i)) :
    let P := design v w (exactChannel U)
    let J := paperJ v w (exactChannel U)
    let D := fun n => Sockets.density P.model P.tag n / log 2
    ∃ x, (∀ y, J y ≤ J x) ∧ (∀ y, J y ≤ liminf D atTop) ∧ limsup D atTop ≤ J x := by
  obtain ⟨x,hm,hl⟩ := direct_upper v w U hs
  exact ⟨x,hm,fun y => (hm y).trans_eq hl.liminf_eq.symm,hl.limsup_eq.le⟩

end Repeated
end Codes.Density
