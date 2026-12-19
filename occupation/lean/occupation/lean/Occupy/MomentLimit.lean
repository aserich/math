module
public import Occupy.Predictor

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

def projected (L : ℕ) (A : Batch r s d) :=
  2 * av univ (fun e => Y A e * predictor L A e) - av univ (fun e => (predictor L A e)^2)

def gapSq (L : ℕ) (A : Batch r s d) :=
  av univ (fun e => (Y A e - predictor L A e)^2)

theorem gapSq_eq (L : ℕ) (A : Batch r s d) :
    gapSq L A = av univ (fun e => (Y A e)^2) - projected L A := by
  have he (e) : (Y A e - predictor L A e)^2 =
      (Y A e)^2 - (2 * (Y A e * predictor L A e) - (predictor L A e)^2) := by ring
  simp only [gapSq,he,av_sub,mul_av,projected]

theorem projected_lower (L : ℕ) (A : Batch r s d) :
    projected L A ≤ av univ (fun e => (Y A e)^2) := by
  have he : 0 ≤ gapSq L A := av_nonneg fun _ _ => sq_nonneg _
  rwa [gapSq_eq,sub_nonneg] at he

theorem projected_limit (P : Params r s d) (L : ℕ) :
    Tendsto (projected L) (large r s d) (𝓝 (budget d (r+s) L)) := by
  have h := ((predictor_mixed_limit P L).const_mul 2).sub (predictor_square_limit P L)
  rw [two_mul,add_sub_cancel_right] at h
  exact h

theorem wiring_second (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    Tendsto (fun A => av univ (fun e => (Y A e)^2))
      (large r s d) (𝓝 (secondLimit r s d)) := by
  refine tendsto_order.mpr ⟨?_,fun _ h => wiring_second_upper P sub h⟩
  intro x hx
  obtain ⟨L,hL⟩ := ((budget_limit P sub).eventually (lt_mem_nhds hx)).exists
  filter_upwards [(projected_limit P L).eventually (lt_mem_nhds hL)] with X h
  exact lt_of_lt_of_le h (projected_lower L X)

theorem gapSq_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) (L : ℕ) :
    Tendsto (gapSq L) (large r s d) (𝓝 (secondLimit r s d - budget d (r+s) L)) := by
  exact ((wiring_second P sub).sub (projected_limit P L)).congr (fun A => (gapSq_eq L A).symm)

/-- The approximating likelihood uses only finitely many short-cycle counts.
    The second limit is taken in the number of lengths retained. -/
theorem project_all (P : Params r s d) (sub : (d:ℝ) < critical r s) (ht : 0 < t) :
    ∀ᶠ L in atTop, ∀ᶠ A in large r s d, gapSq L A < t := by
  filter_upwards [(budget_limit P sub).eventually
    (lt_mem_nhds (sub_lt_self (secondLimit r s d) ht))] with L hL
  exact (gapSq_limit P sub L).eventually (gt_mem_nhds (sub_lt_comm.mp hL))
end
end Occupy
