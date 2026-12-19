module
public import Planting.Events

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

theorem density_norm (hn : 0 < avgZ r n m d k h) :
    av (allowed n m d k h) (density r h) = 1 := by
  unfold density
  rw [av_div]
  exact div_self hn.ne'

theorem log_tight (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in sizes r s d,
      uniformLaw h (fun e : Instance d (r+s) n => socketSolutions r e = 0 ∨
        B < |log (socketSolutions r e) - log (avgZ r n (d*n/(r+s)) d (r+s) h)|) < ε := by
  obtain ⟨t,ht,he⟩ := small_density P sub h (half_pos hε)
  let u := 4 / ε
  have hu : 0 < u := by unfold u; positivity
  let B := |log t| + |log u| + 1
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [he,positive_support P h] with n hh hn
  let S := allowed n (d*n/(r+s)) d (r+s) h
  have hd := prob_markov (S:=S) (f:=density r h) (fun _ _ => density_nonneg _ _ _) hu
  rw [density_norm hn.2] at hd
  have hu' : 1/u < ε/2 := by rw [show 1/u=ε/4 by unfold u; field_simp]; linarith
  refine (prob_mono ?_).trans_lt ((prob_union S _ _).trans_lt
    ((add_lt_add hh (hd.trans_lt hu')).trans_le (add_halves ε).le))
  intro e _ hf
  by_contra! hbad
  have hx := ht.trans hbad.1
  have hz : socketSolutions r e ≠ 0 := by
    intro hg
    unfold density at hx
    rw [hg, zero_div] at hx
    exact (lt_irrefl _ hx)
  obtain hf' | hf' := hf
  · exact hz hf'
  have hg := log_le_log ht hbad.1.le
  have hg' := log_le_log hx hbad.2.le
  rw [← log_div hz hn.2.ne'] at hf'
  change B < |log (density r h e)| at hf'
  apply hf'.not_ge
  unfold B
  exact abs_le.mpr ⟨by linarith [neg_abs_le (log t), abs_nonneg (log u)],
    by linarith [le_abs_self (log u),abs_nonneg (log t)]⟩

end
end Occupy.Statement
