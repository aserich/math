module
public import Occupy.Squares

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

def tiltMass (h : ℕ) (A : Batch r s d) := av (avoid h A) (Y A)

theorem marked_rate (P : Params r s d) (h : ℕ) :
    exp (activity d (r+s) 2 h (fun _ => -1)) =
      noRate d (r+s) h * exp (-drift d (r+s) h) := by
  rw [noRate,← exp_add]
  unfold drift activity
  rw [← sum_neg_distrib,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [intensity_two P.hk]; ring

theorem planted_spacing (P : Params r s d) (L : ℕ) :
    Tendsto (fun X => av univ fun e => Y X e * (if ¬Spaced L e then 1 else 0))
      (large r s d) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => av_nonneg fun e _ => by
    split <;> simp [Y_nonneg]) ?_
    ((tendsto_const_nhds (x:=markedError d (r+s) 2 L)).div_atTop (manyR r s d))
  filter_upwards [(many _ _ _).eventually (eventually_ge_atTop (2*(2*L+2*L)))] with X h
  rw [bias P X]
  refine av_le (bits_ne X) fun x hx => av_le (masks_ne _ _ _) fun v hv => ?_
  have hg := (plantedColor P hx hv).unspaced L h
  rw [Fintype.card_bool] at hg
  refine le_trans (av_mono ?_) hg
  intro e _
  by_cases he : Spaced L e <;> simp [he]

theorem tiltMass_limit (P : Params r s d) (h : ℕ) :
    Tendsto (tiltMass h) (large r s d) (𝓝 (exp (-drift d (r+s) h))) := by
  let G (A : Batch r s d) (e : Wire A) := Y A e * generating h (fun _ => -1) e
  let H (A : Batch r s d) (e : Wire A) := if e ∈ avoid h A then Y A e else 0
  have he := planted_spacing P h
  have hg := planted_generating P h (fun _ => -1)
  have hlo := hg.sub he
  rw [sub_zero] at hlo
  have hh (A : Batch r s d) (e : Wire A) : H A e ≤ G A e ∧
      G A e - Y A e * (if ¬Spaced h e then 1 else 0) ≤ H A e := by
    have h0 := Y_nonneg A e
    unfold G H
    rw [nil_generator]
    by_cases hn : NoCycles h e
    · simp [avoid,hn,hn.nil]
      split <;> simp [h0]
    simp only [avoid,mem_filter,mem_univ,true_and,ite_eq_right hn]
    by_cases hu : isolated h e ∅ = ∅
    · have h' : ¬Spaced h e := fun g => hn (no_if_spaced hu g)
      simp [hu,h',h0]
    simp only [ite_eq_right hu,mul_zero,le_refl,true_and]
    split <;> simp [h0]
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f:=fun A => av univ (H A)) hlo hg
    (fun X => by rw [← av_sub]; exact av_mono fun e _ => (hh X e).2)
    (fun X => av_mono fun e _ => (hh X e).1)
  have h0 : 0 < noRate d (r+s) h := exp_pos _
  have g := ht.div (avoid_limit P h) h0.ne'
  rw [marked_rate P,mul_div_cancel_left₀ _ h0.ne'] at g
  refine g.congr fun A => ?_
  rw [tiltMass,av_leave (Wire A) (avoid h A)]
  change av univ (H A) / _ = _
  congr 1
  apply av_congr
  intro e _
  by_cases he : e ∈ avoid h A <;> simp [H,he]
end
end Occupy
