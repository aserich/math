import Incidence.Condition
open Selection Sockets Finset Filter Topology MeasureTheory
noncomputable section
namespace Codes.Compare

variable {Q S Y : Type} [Fintype Q] [Fintype S] [DecidableEq Y]
    {d m k : ℕ} {a b : ℝ} {D : Rate S} {P : Profile Q Y d m k}


variable [Nonempty Q]
variable {A : Fin d → Type} {T : Fin m → Type}
    [∀ i, MeasurableSpace (A i)] [∀ r, MeasurableSpace (T r)]
    (p : Fin d → Selection.Dist Q) (v : Fin k → Fin d) (w : Fin k → Fin m)
    (tag : Fin k → Y) (L : ∀ i, Q → Measure (A i))
    (W : ∀ r, ({j // w j = r} → Q) → Measure (T r))
    [∀ i x, IsProbabilityMeasure (L i x)] [∀ r z, IsProbabilityMeasure (W r z)]

theorem simple_channels :
    let P := profileLaw p v w tag L W
    ∃ c, IsGreatest {z | ∃ μ, P.step 1 μ = μ ∧ P.uncertainty 1 μ = z} c ∧
        Tendsto P.posteriorEntropy atTop (𝓝 c) ∧
        Tendsto (fun n => Simple.average (Simple.simple P.tag P.home P.check n)
          (Simple.onWire P.model) / n / d) atTop (𝓝 c) := by
  obtain ⟨_,hs,hl,hw⟩ := site_channels p v w tag L W
  exact Simple.profile_measurable hs hl hw
end Codes.Compare
