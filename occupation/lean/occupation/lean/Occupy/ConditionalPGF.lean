module
public import Occupy.Exclusion

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

def means (d k h L : ℕ) (i : Fin L) := intensity d k 1 (h+i.val+1)
def eraseTest (h : ℕ) (t : Fin L → ℝ) (j : ℕ) :=
  if j ≤ h then -1 else if h' : j-(h+1) < L then t ⟨j-(h+1),h'⟩ - 1 else 0

theorem erase_left (h : ℕ) (t : Fin L → ℝ) (j : ℕ) (hj : j ≤ h) :
    eraseTest h t j = -1 := by simp [eraseTest,hj]

theorem erase_right (h : ℕ) (t : Fin L → ℝ) (i : Fin L) :
    eraseTest h t (h+i.val+1) = t i-1 := by
  simp [eraseTest,show ¬h+i.val+1 ≤ h by omega,show h+i.val+1-(h+1)=i.val by omega]

theorem erase_activity (h d k : ℕ) (t : Fin L → ℝ) :
    exp (activity d k 1 (h+L) (eraseTest h t)) =
      noRate d k h * exp (∑ i, (t i-1) * means d k h L i) := by
  unfold noRate activity
  rw [← exp_add,sum_range_add]
  congr 2
  · exact sum_congr rfl fun i hi => by rw [erase_left _ _ _ (mem_range.mp hi)]
  rw [sum_range]
  exact sum_congr rfl fun i _ => by rw [erase_right,means]

theorem erase_test_value (t : Fin L → ℝ) (he : e ∈ avoid h A) :
    generating (h+L) (eraseTest h t) e = ∏ i, t i ^ counts h L e i := by
  rw [group_cycles ((mem_filter.mp he).2)]
  exact prod_congr rfl fun i _ => by rw [erase_right]; ring_nf

theorem erase_sandwich (h : ℕ) (t : Fin L → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (A : Batch r s d) :
    let F (e : Wire A) := if e ∈ avoid h A then ∏ i, t i ^ counts h L e i else 0
    av univ (generating (h+L) (eraseTest h t) : Wire A → ℝ) -
        prob univ (fun e : Wire A => ¬Spaced (h+L) e) ≤ av univ F ∧
    av univ F ≤ av univ (generating (h+L) (eraseTest h t) : Wire A → ℝ) := by
  have hh (j : ℕ) : 0 ≤ 1+eraseTest h t j ∧ 1+eraseTest h t j ≤ 1 := by
    unfold eraseTest
    split_ifs with h1 h2
    · norm_num
    · exact by simpa [add_comm] using ht ⟨_,h2⟩
    · norm_num
  have hg (e : Wire A) : 0 ≤ generating (h+L) (eraseTest h t) e ∧
      generating (h+L) (eraseTest h t) e ≤ 1 :=
    ⟨prod_nonneg fun _ _ => (hh _).1,prod_le_one₀ (fun _ _ => (hh _).1)
      (fun _ _ => (hh _).2)⟩
  dsimp only
  rw [prob,← av_sub]
  constructor
  · apply av_mono
    intro e _
    by_cases he : e ∈ avoid h A
    · rw [ite_eq_left he,erase_test_value t he]
      split <;> linarith
    rw [ite_eq_right he]
    split
    · exact sub_nonpos.mpr (hg e).2
    rw [exclusion_zero (not_not.mp ‹_›) (h:=h) (by simpa [avoid] using he) _
      (erase_left _ _),sub_zero]
  · apply av_mono
    intro e _
    split
    · exact (erase_test_value t ‹_›).symm.le
    exact (hg e).1


theorem erased_counts (P : Params r s d) (h L : ℕ) {b : ℝ} (f : (Fin L → ℕ) → ℝ)
    (hf : ∀ x, |f x| ≤ b) :
    Pass (large r s d) (avoid h) (fun _ => counts h L) (independent (means d (r+s) h L)) f := by
  refine poisson_from_pgf (W:=Wire) (T:=fun X : Batch r s d => (counts h L : Wire X → Fin L → ℕ))
    (a:=means d (r+s) h L) (many_avoid P h) (fun _ => intensity_nn P.hd2 P.hk _) ?_ _ hf
  intro t ht
  have H := ordinary_generating P (h+L) (eraseTest h t)
  have G := H.sub (spacing_limit P (h+L))
  rw [sub_zero] at G
  let F (A : Batch r s d) (e : Wire A) := if e ∈ avoid h A then ∏ i, t i ^ counts h L e i else 0
  have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f:=fun A => av univ (F A)) G H
    (fun X => (erase_sandwich h t ht X).1) (fun X => (erase_sandwich h t ht X).2)
  have h0 : 0 < noRate d (r+s) h := exp_pos _
  have g := hc.div (avoid_limit P h) h0.ne'
  rw [erase_activity,mul_div_cancel_left₀ _ h0.ne'] at g
  refine g.congr fun A => ?_
  rw [av_leave (Wire A) (avoid h A)]
  change av univ (F A) / _ = _
  congr 1
  apply av_congr
  intro e _
  by_cases he : e ∈ avoid h A <;> simp [F,he]
end
end Occupy
