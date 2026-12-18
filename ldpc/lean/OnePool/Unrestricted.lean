module
public import OnePool.Replacement

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

variable [Fintype Q] [DecidableEq Y] [Nonempty S] [Nonempty Q]

theorem upper (l : Ready M tag b) (h : Tangent M.factor tag)
    (ho : Maximum M (stage Q k 1) c) (μ : Fin k → Trial Q) (hm : Aligned tag μ) :
    J M (stage Q k 1) μ ≤ c := by
  let ν := fun n i => (μ i).map (quantize n)
  have hn (n) : Aligned tag (ν n) := by
    intro i j he
    simp [ν,hm i j he]
  have ha (n) : J M (stage Q k 1) (ν n) ≤ c := by
    rw [value]
    exact affine l (finite_test l.fac fun i => finite_map (μ i) (quantize n))
      (price_support l.fac.toChan h (hn n)) ho
  have hc := l.sound.J_ct (stage_allowed Q k l.ge
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩))
  have ht : Tendsto ν atTop (𝓝 μ) := tendsto_pi_nhds.mpr fun i => refine_grid (μ i)
  exact le_of_tendsto (hc.continuousAt.tendsto.comp ht) (Eventually.of_forall ha)

omit [Nonempty S] [Nonempty Q] in
theorem aligned_update (l : Ready M tag b) (μ : Fin k → Trial Q) :
    Aligned tag (B M (stage Q k 1) μ) := by
  intro i j h
  unfold B cavity transposeLaws
  rw [l.routing]
  apply av_ext
  intro f hf
  rw [lawSum_av _ _ _ hf,lawSum_av _ _ _ hf,routes_equal h]

/-- Selection over all trials constant on each class, whenever the
    multilinear check functional has the common-law tangent bound.
    The maximizer can be taken fixed. -/
theorem unrestricted (l : Ready M tag b) (h : Tangent M.factor tag) :
    ∃ μ, B M (stage Q k 1) μ = μ ∧ Aligned tag μ ∧
      (∀ ν, Aligned tag ν → J M (stage Q k 1) ν ≤ J M (stage Q k 1) μ) ∧
      Tendsto (Sockets.density M tag) atTop (𝓝 (J M (stage Q k 1) μ)) := by
  obtain ⟨μ,he,hmax,ht⟩ := l.attained
  refine ⟨μ,he,he ▸ aligned_update l μ,?_,ht⟩
  exact upper l h ⟨μ,he,rfl,hmax⟩


end
end OnePool
