module

public import OddSpin.HjCompact

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {K : ℕ} [NeZero K] {N : ℕ} {b : ℝ}

def originK (K : ℕ) : PointK K := present 0

def chart (K : ℕ) [NeZero K] (b : ℝ) (hb : Small b) : Projection (PointK K) where
  x q := rho b * avgK (diagonal q) 0
  y q := rho b * avgK (diagonal q) 1
  z q := finalK (diagonal q)
  xp q := mul_nonneg hb.rho_pos.le (avg_nn q _)
  yp q := mul_nonneg hb.rho_pos.le (avg_nn q _)
  zp := final_nn
  xc := continuous_const.mul (avg_cts _)
  yc := continuous_const.mul (avg_cts _)
  zc := final_cts
  compact := radius_compact hb

theorem origin_values (K : ℕ) [NeZero K] (hb : Small b) :
    (chart K b hb).x (originK K) = 0 ∧ (chart K b hb).y (originK K) = 0 ∧
    (chart K b hb).z (originK K) = 0 := by
  simp [chart,originK,avgK,diagonal,finalK,present,path,dot]

/-- At every path, compute the Gaussian recursion using any array of
    matrix factors for that path. -/
def StartsAt (b : ℝ) (f : ℝ → PointK K → ℝ) :=
  ∀ C : Stack K, f 0 (present C) = psi b C

theorem initial_from_recursion (hb : Small b) {f : ℝ → PointK K → ℝ}
    (h : StartsAt b f) : Initial b (chart K b hb) f := by
  have ha (C : Stack K) (i : Fin 3) : f 0 (present C) ≤
      priorLog b - axisBias b i + log 2 + avgK (diagonal (present C)) i := by
    rw [h C,avg_eq]
    exact psi_pure b C i
  constructor
  · rintro ⟨_,C,rfl⟩
    change f 0 (present C) ≤ priorLog b + g (diagonal (present C) (lastK K) 2)
    rw [h C,←finish_eq]; exact psi_heat b C
  · rintro ⟨_,C,rfl⟩
    simpa [chart,present,axisBias,mul_div_cancel_left₀ _ hb.rho_pos.ne'] using ha C 0
  · rintro ⟨_,C,rfl⟩
    simpa [chart,present,axisBias,mul_div_cancel_left₀ _ hb.rho_pos.ne'] using ha C 1

theorem grid_gap (hb : Small b) (hN : 0 < N) {f : ℝ → PointK K → ℝ}
    (hf : Subsolution b (chart K b hb) f) (h0 : StartsAt b f) :
    f 1 (originK K) + b^2/100 ≤ freeEnergy N b := by
  obtain ⟨h1,h2,h3⟩ := origin_values K hb
  rw [model_eq hb hN]
  exact finite_gap hb hf (initial_from_recursion hb h0) _ h1 h2 h3 hN _

end
end OddSpin.HJ

