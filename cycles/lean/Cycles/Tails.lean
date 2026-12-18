module
public import Cycles.Weak

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real Filter Topology
open scoped Classical

def DegreeUI (Gs : ℕ → Graph) :=
  ∀ ε > (0:ℝ), ∀ᶠ d in atTop, ∀ j, (Gs j).degreeTail d < ε

variable {Gs : ℕ → Graph} {μ : Law} {q w : ℝ}

/-- The cutoff lemma for any functional with bounded change per deleted
edge and a pressure formula on bounded-degree limits. -/
theorem via_cutoff (h : Weak Gs μ) (hu : DegreeUI Gs) (P : Graph → ℝ)
    (V : Law → ℝ) {L : ℝ} (hn : 0 ≤ L)
    (hl : ∀ (G : Graph) (F : Finset G.E), |P G - P (G.retain F)| ≤
      ((univ \ F).card:ℝ) / G.n * L)
    (ht : ∀ {H : ℕ → Graph} {ν : Law}, Sofic H ν →
      Tendsto (fun j => P (H j)) atTop (𝓝 (V ν))) :
    Tendsto (fun d => V (cutLaw μ d)) atTop (𝓝 (limUnder atTop (fun d => V (cutLaw μ d)))) ∧
    Tendsto (fun j => P (Gs j)) atTop (𝓝 (limUnder atTop (fun d => V (cutLaw μ d)))) := by
  have hh : Tracks (fun j (_ : Unit) => P (Gs j)) (fun d _ => V (cutLaw μ d)) := by
    intro ε he
    have hp : 0 < L+1 := by linarith
    filter_upwards [hu _ (div_pos (half_pos he) hp)] with d hd
    have hc := ht (H := fun j => (Gs j).cutGraph d)
      ⟨cut_local h d, d, fun j => (Gs j).cut_degree d⟩
    filter_upwards [Metric.tendsto_nhds.mp hc _ (half_pos he)] with j hj _
    rw [Real.dist_eq] at hj
    have ha : |P (Gs j) - P ((Gs j).cutGraph d)| < ε/2 := by
      have hf := (Gs j).lost_edges d
      have ht := (lt_div_iff₀ hp).mp (hf.trans_lt (hd j))
      refine (hl (Gs j) ((Gs j).light d)).trans_lt (lt_of_le_of_lt ?_ ht)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (div_nonneg (Nat.cast_nonneg _) (Gs j).n_pos.le)
    exact (abs_sub_le _ (P ((Gs j).cutGraph d)) _).trans_lt ((add_lt_add ha hj).trans_eq (add_halves _))
  exact ⟨hh.tends (),hh.limit ()⟩

theorem ui_locality (h : Weak Gs μ) (hu : DegreeUI Gs) (hq : 1 < q) (hw : 0 ≤ w) :
    Tendsto (fun j => (Gs j).P q w) atTop
      (𝓝 (limUnder atTop (fun d => pressure (cutLaw μ d) q w))) :=
  (via_cutoff h hu (fun G => G.P q w) (fun ν => pressure ν q w)
    (log_nonneg (show 1 ≤ 1+w from le_add_of_nonneg_right hw))
    (fun G F => G.retain_estimate F hq.le hw) (fun hs => hs.limit hq hw)).2

end
end Cycles.Graph
