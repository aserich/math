module
public import Bethe.TariffLimit

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {d r : ℕ} {W δ c : ℝ} {Q : Palette} {U : ℕ → Tree} {f : ℝ → ℝ}

def low (T : Tree) (d : ℕ) (v : T.V) := if T.degree v ≤ d then (T.degree v:ℝ) else 0
def high (T : Tree) (d : ℕ) (v : T.V) := if d < T.degree v then (T.degree v:ℝ) else 0

def UI (U : ℕ → Tree) :=
  ∀ ε > (0:ℝ), ∃ d, ∀ n, (∫ v, (U n).high d v ∂(U n).μ) ≤ ε

theorem low_le (T : Tree) (d : ℕ) (v : T.V) :
    T.low d v ∈ Set.Icc (0:ℝ) (T.degree v) ∧ T.low d v ≤ d := by
  unfold low; split
  next h => exact ⟨⟨Nat.cast_nonneg _,le_rfl⟩,Nat.cast_le.mpr h⟩
  exact ⟨⟨le_rfl,Nat.cast_nonneg _⟩,Nat.cast_nonneg _⟩

theorem low_m (T : Tree) (d : ℕ) : Measurable (T.low d) :=
  meas_discrete (fun i => if i ≤ d then (i:ℝ) else 0) T.mdegree

theorem low_int (T : Tree) (d : ℕ) : Integrable (T.low d) T.μ :=
  int_bound (T.low_m d) (L:=d) fun v =>
    (abs_of_nonneg (T.low_le d v).1.1).trans_le (T.low_le d v).2

theorem high_eq (hm : T.FiniteMean) (d : ℕ) :
    (∫ v, T.high d v ∂T.μ) = T.degreeMean - ∫ v, T.low d v ∂T.μ := by
  rw [degreeMean,← integral_sub hm (T.low_int d)]
  exact integral_congr_ae (Eventually.of_forall fun v => by
    unfold low high;by_cases hv : T.degree v ≤ d <;> simp [hv,← not_le])

theorem low_limit (hm : T.FiniteMean) :
    Tendsto (fun d => ∫ v, T.low d v ∂T.μ) atTop (𝓝 T.degreeMean) := by
  refine tendsto_integral_of_dominated_convergence (fun v => (T.degree v:ℝ))
    (fun d => (T.low_m d).aestronglyMeasurable) hm
    (fun d => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.low_le d v).1.1]
      exact (T.low_le d v).1.2) (Eventually.of_forall fun v => ?_)
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop (T.degree v)).mono fun _ hv =>
    (ite_eq_left hv).symm)

theorem Local.low_limit (h : T.Local U W) (d : ℕ) :
    Tendsto (fun n => ∫ v, (U n).low d v ∂(U n).μ) atTop (𝓝 (∫ v, T.low d v ∂T.μ)) := by
  obtain ⟨_,_,he⟩ := h 1 one_pos
  exact he.integral (H:=fun _ => True) trivial (fun _ => trivial) 0 (fun S _ => S.low d)
    (C:=d) (fun S _ v => (abs_of_nonneg (S.low_le d v).1.1).trans_le (S.low_le d v).2)
    fun _ _ _ _ _ _ hh => by rw [low,low,(code_base hh).2]

theorem Local.mean_limit (h : T.Local U W) (hm : T.FiniteMean) (hn : ∀ n, (U n).FiniteMean)
    (hi : UI U) :
    Tendsto (fun n => (U n).degreeMean) atTop (𝓝 T.degreeMean) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨d,hd⟩ := ((Tree.low_limit hm).eventually (lt_mem_nhds hb)).exists
    filter_upwards [(h.low_limit d).eventually (lt_mem_nhds hd)] with n en
    exact lt_of_lt_of_le en (integral_mono ((U n).low_int d) (hn n)
      (fun v => ((U n).low_le d v).1.2))
  intro b hb
  obtain ⟨d,hd⟩ := hi ((b-T.degreeMean)/2) (half_pos (sub_pos.mpr hb))
  have hl : (∫ v, T.low d v ∂T.μ) ≤ T.degreeMean :=
    integral_mono (T.low_int d) hm (fun v => (T.low_le d v).1.2)
  filter_upwards [(h.low_limit d).eventually (gt_mem_nhds
    (show (∫ v, T.low d v ∂T.μ) < (b+T.degreeMean)/2 by linarith))] with n he
  specialize hd n
  rw [high_eq (hn n)] at hd
  linarith

end
end Bethe.Tree
