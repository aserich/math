module
public import Bethe.Lower

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

def subP (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (F : Finset G.E) :=
  (log (G.Zsub c b w F) - ∑ e ∈ F, log (1+w e)) / G.n

theorem subP_all (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) :
    subP c b w univ = G.P c b w := by rw [subP,Zsub_all,P]

theorem Zsub_step (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (he : e ∉ F) :
    G.Zsub c b w (insert e F) ≤ G.Zsub c b w F * (1+w e) := by
  rw [Zsub_insert hc b w he,Zsub,Finset.sum_mul]
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_right (hw e) (ratio_allowed hc hb A _).2)) (weight_nn hc b hw _)

theorem subP_anti (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) {H : Finset G.E} (h : F ⊆ H) :
    subP c b w H ≤ subP c b w F := by
  suffices ∀ D, subP c b w (D ∪ F) ≤ subP c b w F by
    simpa [union_eq_left.mpr h] using this H
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e H _ ih =>
    rw [insert_union]
    by_cases he : e ∈ H ∪ F
    · rwa [insert_eq_of_mem he]
    refine le_trans ?_ ih
    unfold subP
    refine div_le_div_of_nonneg_right ?_ G.n_pos.le
    have ha := log_le_log (Zsub_pos hc b hw _) (Zsub_step hc hb hw he)
    have hp : 0 ≤ w e := hw _
    rw [log_mul (Zsub_pos hc _ hw _).ne' (by positivity)] at ha
    rw [sum_insert he]; linarith only [ha]

theorem subP_empty (hc : 0 < c) (b : G.V → ℝ) (w : G.E → ℝ) :
    subP c b w ∅ = (∑ i, log (exp (b i) + c)) / G.n := by
  simp only [subP,Zsub,powerset_empty,sum_singleton,weight,Finset.prod_empty,one_mul,clusters,
    Graph.prod_empty,sum_singleton,sum_empty,sub_zero]
  rw [log_prod (fun _ _ => by positivity)]

theorem P_independent (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    G.P c b w ≤ (∑ i, log (exp (b i)+c)) / G.n := by
  rw [← subP_all,← subP_empty hc b w]
  exact subP_anti hc hb hw (empty_subset _)

theorem all_plus (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) :
    G.value c b w (fun _ => 1) = (∑ i, b i) / G.n := by
  simp [value,bulk,K_one hc (hw _),site,h,negMulLog]

theorem B_floor (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    (∑ i, b i) / G.n ≤ G.Bval c b w := by
  rw [← all_plus hc b hw]
  exact le_B hc hb hw fun _ => one_allowed hc

theorem P_field (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    G.P c b w ≤ (∑ i, b i) / G.n + log (1+c) := by
  refine (P_independent hc hb hw).trans ?_
  have ha (i : G.V) : log (exp (b i) + c) ≤ b i + log (1+c) := by
    have ht : 1 ≤ exp (b i) := one_le_exp_iff.mpr (hb i)
    rw [← log_exp (b i)] -- use the product form
    rw [exp_log (exp_pos _),← log_mul (exp_pos _).ne' (by positivity)]
    exact log_le_log (by positivity) (by nlinarith)
  have hs := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun i _ => ha i) G.n_pos.le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ G.n_pos.ne'] at hs
  exact hs

theorem gap_bounds (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    G.P c b w - G.Bval c b w ∈ Set.Icc (0:ℝ) (log (1+c)) :=
  ⟨sub_nonneg.mpr (lower hc hb hw), by linarith only [P_field hc hb hw,B_floor hc hb hw]⟩

end
end Bethe.Graph
