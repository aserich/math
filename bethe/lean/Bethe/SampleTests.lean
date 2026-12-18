module
public import Bethe.SampleTransfer

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

open Bethe.Tree
abbrev Test := ℕ ⊕ (ℕ × ℕ × ℕ)
def palette (W : ℝ) (i : ℕ) := (fine_exists W (bias_pos i)).choose

theorem fine (W : ℝ) (i : ℕ) : (palette W i).Fine W (bias i) :=
  (fine_exists W (bias_pos i)).choose_spec

namespace Config
variable (C : Config) {W c : ℝ} (D : Data W) [D.Positive] (hc : 0 < c)

def error : Test → C.Sample W → ℝ
  | .inl r => C.cycleFraction r
  | .inr (j,r,i) => fun ω =>
    (C.density hc (palette W j) r i ω - atom D.limitTree (palette W j) r i)^2

theorem error_range (i : Test) (ω : C.Sample W) : C.error D hc i ω ∈ Set.Icc (0:ℝ) 1 := by
  rcases i with r|⟨j,r,i⟩
  · exact ⟨measureReal_nonneg,measureReal_le_one⟩
  exact unit_diff ⟨measureReal_nonneg,measureReal_le_one⟩ (atom_unit ..)

theorem error_meas (i : Test) : Measurable (C.error D hc i) := by
  rcases i with r|⟨j,r,i⟩
  · exact C.cycle_meas r
  exact ((C.density_meas hc (palette W j) r i).sub_const _).pow_const _

end Config

theorem of_square {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => (f n-a)^2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have he := h.sqrt
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using he

namespace Empirical
variable {C : ℕ → Config} {W c : ℝ} {D : Data W} [D.Positive] (h : Empirical C D)
    (K : Fields D) (hc : 0 < c)

include h in
theorem test_means (i : Test) :
    Tendsto (fun n => ∫ ω, (C n).error D hc i ω ∂(C n).law K) atTop (𝓝 0) := by
  rcases i with r|⟨j,r,i⟩
  · exact h.acyclic K (palette W 0) r hc
  exact h.variance K (palette W j) r hc i

theorem local_of_tests (x : ∀ n, (C n).Sample W)
    (he : ∀ i, Tendsto (fun n => (C n).error D hc i (x n)) atTop (𝓝 0)) :
    TreeSequence (G:=fun n => (x n).1.graph) (fun n => (C n).model hc (x n)) D.limitTree c W := by
  refine ⟨fun _ => rfl,fun _ => Config.bounded ..,D.branches.bounded,?_,?_⟩
  · intro r
    exact (he (.inl r)).congr' (Eventually.of_forall fun n => (C n).bad_eq r (x n))
  intro δ hδ
  obtain ⟨j,hj⟩ := (bias_lim.eventually (gt_mem_nhds hδ)).exists
  refine ⟨palette W j,fun _ hu _ hv hh => (fine W j _ hu _ hv hh).trans hj,observes ?_⟩
  intro r i
  exact of_square (he (.inr (j,r,i)))

end Empirical
end
end Bethe.CM
