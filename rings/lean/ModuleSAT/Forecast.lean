module
public import ModuleSAT.Profile

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

variable [NeZero n]

/-- Loss for a batch of l probes is bracketed by its initial and final rates. -/
theorem batch_probe (P : Ensemble G n) (C : AddSubgroup G) (l : ℕ) :
    let Q := P ⊠ₘ copies (unary n C) l
    l * Q.E (fee C) ≤ P.E hsize - Q.E hsize ∧
    P.E hsize - Q.E hsize ≤ l * P.E (fee C) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let Q := P ⊠ₘ copies (unary n C) l
    have hg := probe_gap Q C
    have h1 := join_below Q (unary n C) _ (fee_mono C)
    have h2 := join_below P (copies (unary n C) l) _ (fee_mono C)
    simp only [copies_succ,← join_assoc,Nat.cast_succ]
    change l * Q.E (fee C) ≤ P.E hsize - Q.E hsize ∧
      P.E hsize - Q.E hsize ≤ l * P.E (fee C) at ih
    change Q.E (fee C) ≤ P.E (fee C) at h2
    constructor <;> linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) l)]

theorem forecast_upper (L : Kernel G n) (C : AddSubgroup G) (l : ℕ) :
    dropBy (copies (unary n C) l) L ≤ l * fee C L := by
  have he := (batch_probe (point L) C l).2
  rw [← dropBy_E,point_E,point_E] at he
  exact he

theorem forecast_lower (P : Ensemble G n) (d l : ℕ) (C : AddSubgroup G) :
    l * (smooth P d).E (fee C) - (smooth P d).E (dropBy (copies (unary n C) l)) ≤
      l * (l * log (Nat.card G) / (d+1:ℝ)) := by
  rw [dropBy_E]
  have h := fee_stable P d (j := l) (copies_mono (pin_probe n C) l) C
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) l),
    (batch_probe (smooth P d) C l).1]

def excess (P : Ensemble G n) (C : AddSubgroup G) (L : Kernel G n) :=
  max (fee C L - P.E (fee C)) 0

theorem excess_est (h : Spread P a) (l : ℕ) (C : AddSubgroup G) :
    l * P.E (excess P C) ≤
      l * P.E (fee C) - P.E (dropBy (copies (unary n C) l)) + 2 * √a := by
  let Q := copies (unary n C) l
  have he : P.E (dropBy Q) ≤ l * P.E (fee C) := by
    rw [← Dist.left]
    exact P.mono fun L => forecast_upper L C l
  refine le_trans ?_ (add_le_add le_rfl (h.loss_l1 Q))
  rw [← P.left,← P.left,← P.sub,← P.add]
  apply P.mono
  intro L
  have hu : dropBy Q L ≤ l * fee C L := forecast_upper L C l
  rw [excess,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  rw [mul_zero,max_le_iff]
  constructor
  · linarith [le_abs_self (dropBy Q L - P.E (dropBy Q))]
  linarith [abs_nonneg (dropBy Q L - P.E (dropBy Q))]

def wobble (P : Ensemble G n) (d : ℕ) (C : AddSubgroup G) :=
  (uni (d+1)).E fun i => (pinned P i).E (excess (pinned P i) C)

def fog (G : Type) [AddCommGroup G] [Finite G] (a : ℝ) (d l : ℕ) : ℝ :=
  l * log (Nat.card G) / (d+1:ℝ) + 2 * √(a + d * log (Nat.card G)^2) / l

theorem wobble_est (h : Spread P a) (d : ℕ) (hl : 0 < l) (C : AddSubgroup G) :
    wobble P d C ≤ fog G a d l := by
  have hh (i : Fin (d+1)) := excess_est ((pin_spread h i).weaken
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)))) l C
  have he := (uni (d+1)).mono hh
  rw [Dist.add,Dist.sub,Dist.left,Dist.left,Dist.const] at he
  have hf := forecast_lower P d l C
  simp only [smooth,sweep,Dist.mix_E] at hf
  unfold fog wobble
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith


theorem row_excess (P : Ensemble G n) (w : Marks G F k) :
    P.E (fun L => (rowCut w n).E (cost L)) ≤ gain w (profile P) +
      k * (∑ C, P.E (excess P C)) := by
  have he (L : Kernel G n) : (rowCut w n).E (cost L) ≤
      gain w (profile P) + k * (∑ C, excess P C L) := by
    refine (row_upper w L).trans ?_
    have h (C : AddSubgroup G) :
        bill (empirical L) C - bill (profile P) C ≤ ∑ T, excess P T L := by
      rw [profile_fee]
      exact (le_max_left _ 0).trans (single_le_sum (f := fun T => excess P T L)
        (fun _ _ => le_max_right _ _) (mem_univ C))
    linarith [gain_est w h]
  refine (P.mono he).trans ?_
  rw [P.add,P.const,P.left,P.sum]

def deviation (G : Type) [AddCommGroup G] [Finite G] (k : ℕ) (a : ℝ) (d l : ℕ) :=
  k * (Fintype.card (AddSubgroup G) * fog G a d l)

theorem row_average (h : Spread P a) (d : ℕ) (hl : 0 < l) (w : Marks G F k) :
    (smooth P d).E hsize - (smooth (P ⊠ₘ rowCut w n) d).E hsize ≤
      gain w (profile (smooth P d)) + deviation G k a d l := by
  rw [smooth_join,join_cost,smooth,sweep,Dist.mix_E]
  apply le_trans ((uni (d+1)).mono fun i => row_excess (pinned P i) w)
  rw [Dist.add,Dist.left,Dist.sum]
  refine add_le_add (gain_sweep w P d) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have he := sum_le_sum (s := univ) (fun C _ => wobble_est h d hl C)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact he

def slack (G : Type) [AddCommGroup G] [Finite G] (k : ℕ) (a : ℝ) (d l : ℕ) :=
  deviation G k a d l + k * (k * log (Nat.card G) / (d+1:ℝ))

theorem row_final (h : Spread P a) (d : ℕ) (hl : 0 < l) (w : Marks G F k) :
    (smooth P d).E hsize - (smooth (P ⊠ₘ rowCut w n) d).E hsize ≤
      gain w (profile (smooth (P ⊠ₘ rowCut w n) d)) + slack G k a d l := by
  unfold slack
  linarith [row_average h d hl w,gain_est w (fee_move P d w)]

end
end ModuleSAT

