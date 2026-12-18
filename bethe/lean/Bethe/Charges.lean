module
public import Bethe.Step

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} {d R : ℕ} {η δ : ℝ}

def Model.charge (M : Model G) (R : ℕ) (δ : ℝ) (i : G.V) (F H : Finset G.E) :=
  if G.Bad (2*R+6) i then h (M.plusMean i F H) else loss δ (M.plusMean i F H)

def Model.reserve (M : Model G) (d R : ℕ) (δ : ℝ) (F H : Finset G.E) :=
  d * ∑ i, M.charge R δ i F H

namespace Model
variable (M : Model G)

theorem reserve_bounds (d R : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1) (F H : Finset G.E) :
    M.reserve d R δ F H ∈ Set.Icc 0 (d * (G.badN (2*R+6) * log 2 + G.n * lossCap δ)) := by
  have h (i : G.V) := (M.plus_allowed i F H).unit M.hc
  constructor
  · apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro i _
    unfold charge;split
    · exact h_nn (h i)
    exact (loss_bound (h i) hd hd').1
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hi (i : G.V) : M.charge R δ i F H ≤
      (if G.Bad (2*R+6) i then log 2 else 0) + lossCap δ := by
    unfold charge;split
    · exact (h_le (h i)).trans (le_add_of_nonneg_right (lossCap_nn hd hd'))
    rw [zero_add]; exact (loss_bound (h i) hd hd').2
  simpa only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,badN,bad,n] using
    sum_le_sum (s:=univ) fun i _ => hi i

end Model

namespace Step
variable (S : Step G) (M : Model G)

def kept (R : ℕ) (δ : ℝ) (i : G.V) :=
  if G.Bad (2*R+6) i then 0 else
    smooth (S.p M) δ (M.plusMean i S.F S.H) (M.plusMean i S.F S.after)
def nearPart (R : ℕ) (δ : ℝ) (i : G.V) :=
  if i ∈ G.ball (G.left S.e) (R+1) then S.kept M R δ i else 0
def farPart (R : ℕ) (δ : ℝ) (i : G.V) :=
  if i ∈ G.ball (G.left S.e) (R+1) then 0 else S.kept M R δ i

theorem charge_nn (R : ℕ) (hd : 0 < δ) (i : G.V) :
    0 ≤ S.drop M (M.charge R δ i) := by
  rw [drop] 
  unfold Model.charge
  rw [site_split]
  split
  · exact S.gain_nn M i
  exact dropLoss_nn (S.prob M) hd ((M.plus_allowed _ _ _).unit M.hc)
    ((M.plus_allowed _ _ _).unit M.hc)

theorem kept_nn (R : ℕ) (hd : 0 < δ) (i : G.V) : 0 ≤ S.kept M R δ i := by
  unfold kept;split
  · exact le_rfl
  exact smooth_nn (S.prob M) hd ((M.plus_allowed _ _ _).unit M.hc)
    ((M.plus_allowed _ _ _).unit M.hc)

theorem near_nn (R : ℕ) (hd : 0 < δ) : 0 ≤ S.nearPart M R δ := by
  intro i;unfold nearPart; split
  · exact S.kept_nn M R hd i
  exact le_rfl

theorem far_nn (R : ℕ) (hd : 0 < δ) (i : G.V) : 0 ≤ S.farPart M R δ i := by
  unfold farPart; split
  · exact le_rfl
  exact S.kept_nn M R hd i

theorem charge_split (R : ℕ) (δ : ℝ) (i : G.V) : S.siteGain M i =
    S.nearPart M R δ i + S.farPart M R δ i + S.drop M (M.charge R δ i) := by
  have ha : S.nearPart M R δ i + S.farPart M R δ i = S.kept M R δ i := by
    unfold nearPart farPart; split <;> simp
  rw [ha,drop]
  unfold kept Model.charge
  rw [site_split]
  split
  · rw [zero_add]; rfl
  rw [siteGain,smooth_add,add_comm];rfl

theorem near_le (R : ℕ) (hd : 0 < δ) (i : G.V) : S.nearPart M R δ i ≤ S.siteGain M i := by
  rw [S.charge_split M R δ i]
  exact le_add_of_nonneg_right (S.far_nn M R hd i) |>.trans
    (le_add_of_nonneg_right (S.charge_nn M R hd i))

theorem near_forest (R : ℕ) (δ : ℝ) : G.Forest (supp (S.nearPart M R δ)) := by
  have hs (i : G.V) (h : i ∈ supp (S.nearPart M R δ)) :
      G.close (G.left S.e) (R+1) i ∧ G.Forest (G.ball i (2*R+6)) := by
    rw [mem_supp] at h
    unfold nearPart kept at h
    split at h
    next hi =>
      split at h
      next => exact (lt_irrefl _ h).elim
      next hh => exact ⟨mem_ball.mp hi,of_not_not hh⟩
    exact (lt_irrefl _ h).elim
  intro T ht hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hc,hf⟩ := hs _ (ht hi)
  apply hf T _ ⟨_,hi⟩
  intro j hj
  exact mem_ball.mpr (((close_symm hc).trans (hs _ (ht hj)).1).mono (by omega))

theorem charge_total (hd : G.bounded d) (R : ℕ) (hδ : 0 < δ) :
    (∑ i, ((G.degree i:ℝ)-1) * S.siteGain M i) ≤
      (∑ i, ((G.degree i:ℝ)-1) * S.nearPart M R δ i) +
      d * (∑ i, S.farPart M R δ i) + S.drop M (M.reserve d R δ) := by
  unfold Model.reserve
  rw [drop_mul,S.drop_sum M (M.charge R δ),Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h1 : (G.degree i:ℝ)-1 ≤ d := (sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr (hd i))
  rw [S.charge_split M R δ i,mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 (S.far_nn M R hδ _)))
    (mul_le_mul_of_nonneg_right h1 (S.charge_nn M R hδ _))

end Step
end
end Bethe
