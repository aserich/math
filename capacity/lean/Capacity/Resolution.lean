module

public import Capacity.Stability

/-! Increasing resolutions of a binary experiment. Fixed equations
are tested against every finite binary-input auxiliary experiment.
A cofinality argument permits a second increasing observation. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Resolution

abbrev Stream := ℕ → BC
def H (x : Stream) := ⨅ n, (x n).residual fair
def pair (x y : Stream) := fun n ↦ (x n).pair (y n)
def const (z : BC) : Stream := fun _ ↦ z
def Same (x y : Stream) := ∀ z : BC,H (pair x (const z)) = H (pair y (const z))

variable {x y z : Stream}

theorem bounded (x : Stream) :
    BddBelow (Set.range fun n ↦ (x n).residual fair) :=
  ⟨0,by rintro _ ⟨n,rfl⟩;exact Ch.residual_nonneg _ _⟩

theorem stage (x : Stream) (n : ℕ) : H x ≤ (x n).residual fair :=
  ciInf_le (bounded x) n

theorem range (x : Stream) : H x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_ciInf fun _ ↦ Ch.residual_nonneg _ _,
    (stage x 0).trans ((Ch.residual_le fair _).trans_eq FD.ent_fair)⟩

theorem hlim (hx : Monotone x) :
    Tendsto (fun n ↦ (x n).residual fair) atTop (𝓝 (H x)) :=
  tendsto_atTop_ciInf (fun _ _ h ↦ Ch.residual_anti _ (hx h)) (bounded x)

theorem swap (x y : Stream) : H (pair x y) = H (pair y x) :=
  congrArg iInf (funext fun n ↦ Ch.residual_swap (x n) (y n))

theorem diagonal (hx : Monotone x) (hy : Monotone y) :
    H (pair x y) = ⨅ k,H (pair x (const (y k))) := by
  apply le_antisymm
  · apply le_ciInf
    intro k
    apply le_ciInf
    intro j
    exact (stage _ (max j k)).trans (Ch.residual_anti fair
      (Ch.pair_mono (hx (le_max_left _ _)) (hy (le_max_right _ _))))
  have hb : BddBelow (Set.range (fun k ↦ H (pair x (const (y k))))) :=
    ⟨0,by rintro _ ⟨k,rfl⟩;exact (range _).1⟩
  exact le_ciInf fun j ↦ (ciInf_le hb j).trans (stage _ j)

theorem Same.context (h : Same x y) (hx : Monotone x) (hy : Monotone y) (hz : Monotone z) :
    H (pair x z) = H (pair y z) := by
  rw [diagonal hx hz,diagonal hy hz]
  exact congrArg iInf (funext fun _ ↦ h _)

theorem Same.eq (h : Same x y) : H x = H y := by
  have he (v : Stream) : H (pair v (const (Ch.null B₂))) = H v := by
    refine congrArg iInf (funext fun n ↦ ?_)
    exact congrArg (fair.ent - ·) (sub_eq_zero.mp (Ch.null_gain fair (v n)))
  rw [← he x,← he y,h]

theorem Same.congr (h : Same x y) (hx : Monotone x) (hy : Monotone y)
    {z' : Stream} (g : Same z z') (hz : Monotone z) (hz' : Monotone z') :
    H (pair x z) = H (pair y z') := by
  rw [h.context hx hy hz,swap y z,g.context hz hz' hy,swap]

theorem pair_mono (hx : Monotone x) (hy : Monotone y) : Monotone (pair x y) :=
  fun _ _ h ↦ Ch.pair_mono (hx h) (hy h)

theorem gLim (hx : Monotone x) (hy : Monotone y) :
    Tendsto (fun n ↦ (y n).gain fair (x n)) atTop (𝓝 (H x - H (pair x y))) := by
  have h := (hlim hx).sub (hlim (pair_mono hx hy))
  simpa only [pair,Ch.residual,sub_sub_sub_cancel_left,Ch.gain] using h

theorem blind {x : Stream} (h : H x = 1) (n : ℕ) : x n ≤ Ch.null B₂ := by
  apply Ch.null_of_m
  refine le_antisymm ?_ (moment_range _ _).1
  have he := stage x n
  rw [h] at he
  have hc := (coeff_sum.sub (law_series (x n).spectrum))
  rw [Ch.spectrum_H] at hc
  have hu := sum_le_hasSum {0} (fun i _ ↦ show
    0 ≤ coeff i - coeff i*(1-moment (x n).spectrum i)
    by linarith only [mul_nonneg (coeff_pos i).le (moment_range (x n).spectrum i).1]) hc
  rw [sum_singleton] at hu
  exact nonpos_of_mul_nonpos_right (by linarith only [he,hu] :
    coeff 0 * moment (x n).spectrum 0 ≤ 0) (coeff_pos _)

end Resolution
end
end Capacity

