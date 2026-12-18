module
public import Bethe.MeanPassage
public import Bethe.WeakLocalLimits

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Graph

def meanDegree (G : Graph) := (∑ i : G.V, (G.degree i:ℝ)) / G.n
def highDegrees (G : Graph) (d : ℕ) :=
  (∑ i : G.V, if d < G.degree i then (G.degree i:ℝ) else 0) / G.n

theorem mean_twice (G : Graph) : G.meanDegree = 2*G.m/G.n := by
  have hh := G.handshake (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [meanDegree,hh]
  unfold m;ring

end Graph

namespace Model
variable {G : Graph} (M : Model G) {w : ℝ}

theorem graph_average : M.unroll.degreeMean = G.meanDegree := by
  rw [Tree.degreeMean,M.unroll_integral (fun v => (M.unroll.degree v:ℝ))]
  simp only [unroll_degree,Graph.meanDegree]

theorem graph_high (d : ℕ) : (∫ v, M.unroll.high d v ∂M.unroll.μ) = G.highDegrees d := by
  rw [M.unroll_integral (M.unroll.high d)]
  simp only [Tree.high,unroll_degree,Graph.highDegrees]

theorem constant_original (hw : ∀ e, M.w e = w) :
    M.original = M.pressure + G.meanDegree * log (1+w) / 2 := by
  simp only [original,pressure,Graph.P,hw,Graph.mean_twice,sum_const,card_univ,nsmul_eq_mul,Graph.m]
  ring

theorem nonnegative : 0 ≤ M.pressure :=
  le_trans ((div_nonneg (sum_nonneg fun i _ => M.hb i)
    G.n_pos.le).trans (Graph.B_floor M.hc M.hb M.hw)) M.lower_bound

end Model

variable {G : ℕ → Graph} {M : ∀ n, Model (G n)} {T : Tree} {c W d w : ℝ}

def DegreeUI (G : ℕ → Graph) :=
  ∀ ε > (0:ℝ), ∃ d, ∀ n, (G n).highDegrees d ≤ ε

/-- Returning to the original convention under uniform integrability. -/
theorem TreeSequence.ui_original (h : TreeSequence M T c W) (hi : DegreeUI G) :
    T.FiniteMean ∧ Tendsto (fun n => (G n).meanDegree) atTop (𝓝 T.degreeMean) ∧
    Tendsto (fun n => (M n).original) atTop
      (𝓝 (T.bethe c + (∫ v, T.bill logWeight v ∂T.μ) / 2)) := by
  have hh : Tree.UI (fun n => (M n).unroll) := by
    simpa only [Tree.UI,DegreeUI,Model.graph_high] using hi
  obtain ⟨hm,he⟩ := h.converges.ui_limit (fun _ => Model.unroll_finite _) hh
  exact ⟨hm,he.congr' (Eventually.of_forall fun _ => Model.graph_average _),h.original_limit hm he⟩

/-- Excess mean degree remains visible in the unnormalized convention,
even if it is concentrated at a vanishing fraction of the vertices. -/
theorem TreeSequence.excess_mean (h : TreeSequence M T c W) (hw : ∀ n e, (M n).w e = w)
    (he : Tendsto (fun n => (G n).meanDegree) atTop (𝓝 d)) :
    T.FiniteMean ∧ T.degreeMean ≤ d ∧
      Tendsto (fun n => (M n).original) atTop (𝓝 (T.bethe c + T.degreeMean * log (1+w)/2
        + (d - T.degreeMean) * log (1+w)/2)) := by
  have hd := h.converges.degree_lsc (fun _ => Model.unroll_finite _)
    (he.congr' (Eventually.of_forall fun n => (M n).graph_average.symm))
  refine ⟨hd.1,hd.2,?_⟩
  rw [show T.bethe c + T.degreeMean * log (1+w) / 2 + (d-T.degreeMean)*log (1+w)/2 =
    T.bethe c + d * log (1+w)/2 by ring]
  exact (h.limits.1.add ((he.mul_const _).div_const 2)).congr'
    (Eventually.of_forall fun n => ((M n).constant_original (hw n)).symm)

theorem infinite_mean_pressure (hw : ∀ n e, (M n).w e = w) (hp : 0 < w)
    (he : Tendsto (fun n => (G n).meanDegree) atTop atTop) :
    Tendsto (fun n => (M n).original) atTop atTop := by
  have hl := log_pos (show (1:ℝ) < 1+w from lt_add_of_pos_right _ hp)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [he.eventually (eventually_ge_atTop (2*a/log (1+w)))] with n hn
  rw [(M n).constant_original (hw n)]
  have hh := (div_le_iff₀ hl).mp hn
  linarith [(M n).nonnegative]

end
end Bethe
