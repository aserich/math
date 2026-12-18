module
public import Sockets.Upper

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [Nonempty Q]
  {k n : ℕ} {a b c t : ℝ} {M : Model S Q k} {tag : Fin k → Y}

/-- Both inequalities for the actual uniform matchings, including hard zeros. -/
theorem Ready.limit (l : Ready M tag b) (ho : Maximum M (stage Q k 1) c) :
    Tendsto (density M tag) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh : 0 < ε/2 := by positivity
  filter_upwards [l.lower (Selection.Dist.uniform Q) ho hh,l.upper ho hh] with n hl hu
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Ready.attained (l : Ready M tag b) :
    ∃ μ, B M (stage Q k 1) μ = μ ∧
      (∀ ν, B M (stage Q k 1) ν = ν → J M (stage Q k 1) ν ≤ J M (stage Q k 1) μ) ∧
      Tendsto (density M tag) atTop (𝓝 (J M (stage Q k 1) μ)) := by
  obtain ⟨c,ho⟩ := l.sound.maximum
    (stage_allowed Q k l.ge (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩))
  have hl := l.limit ho
  obtain ⟨μ,hμ,rfl,hm⟩ := ho
  exact ⟨μ,hμ,hm,hl⟩

end
end Sockets

