module
public import UE.Below

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}
variable {A : Type} [Fintype A] {L : UE.Dist A} {U : A → UE.Dist V}
  {D' R' : UE.Dist (Row V k)}

theorem pooled_trial (R : UE.Dist (Row V k)) (F : Board V) (S : Finset V) (l : ℕ) :
    F S + l * R.E (fun u => inside u S) ≤ pooled R l F := by
  induction l generalizing F with
  | zero => simpa [pooled_zero] using to_peak F S
  | succ l ih =>
    rw [pooled_succ]
    refine le_trans ?_ (R.mono (fun u => ih (F+inside u)))
    simp only [Pi.add_apply,Dist.add,Dist.const,Nat.cast_succ]
    linarith

def Wide (R : UE.Dist (Row V k)) (t p : ℝ) :=
  ∀ S : Finset V, t * Fintype.card V ≤ (S.card:ℝ) → p ≤ R.E fun u => inside u S

theorem Wide.cut (hw : Wide D' t p) (ht : 0 ≤ t) (hb : b ≤ 1)
    (hl : (1-b) * Fintype.card V ≤ l*p) (S : Finset V) :
    (1-b) * S.card ≤ l * D'.E (fun u => inside u S) + (1-b)*t*Fintype.card V := by
  have hn := sub_nonneg.mpr hb
  by_cases hs : t * Fintype.card V ≤ (S.card:ℝ)
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hn).trans
      (hl.trans (mul_le_mul_of_nonneg_left (hw _ hs) (by positivity)))
  have hh : 0 ≤ D'.E fun u => inside u S :=
    D'.nonneg fun u => ((inside_gain u).bounds S).1
  rw [mul_assoc (1-b) t]
  exact (mul_le_mul_of_nonneg_left (le_of_not_ge hs) hn).trans
    (le_add_of_nonneg_left (by positivity))

theorem Wide.sprinkle (hw : Wide D' t p) (ht : 0 ≤ t) (hb : b ≤ 1)
    (hl : (1-b) * Fintype.card V ≤ l*p) (x : Table V m k) :
    hall b x ≤ pooled D' l (grant (debit V 1) inside x) + (1-b)*t*Fintype.card V := by
  apply peak_le
  intro S
  have he := pooled_trial D' (grant (debit V 1) inside x) S l
  simp only [grant_apply,debit] at he ⊢
  linarith only [he,hw.cut ht hb hl S]

theorem Wide.compare (hw : Wide D' t p) (ht : 0 ≤ t) (hb : b ≤ 1)
    (hl : (1-b) * Fintype.card V ≤ l*p) (hd : Dominates D' R ε) (m : ℕ) :
    (iid R m).E (hall b) ≤ (iid D' (l+m)).E (hall 1) + m*ε + (1-b)*t*Fintype.card V := by
  refine ((iid R m).mono (fun x => hw.sprinkle ht hb hl x)).trans ?_
  rw [Dist.add,Dist.const]
  refine add_le_add_left ?_ _
  change (iid R m).E _ ≤ pooled D' (l+m) (debit V 1) + _
  rw [pooled_add,← (iid D' l).const (m*ε),← Dist.add]
  simp only [pooled]
  rw [Dist.swap]
  apply Dist.mono
  intro y
  simp_rw [grant_swap (debit V 1) inside _ inside y]
  exact hd.compare (legal_debit.grant inside_gain y) m

end
end UE

