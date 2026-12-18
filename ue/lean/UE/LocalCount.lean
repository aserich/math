module
public import UE.Extensions

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {i : ℕ}

def partialRules (W : Rules A M k) (x : Table V m k) (s : Config M m)
    (S : Finset V) (e : Fin m) (u : Row A k) :=
  internal S (x e) → W.test (s e) u

def lost (A : Type) [Fintype A] (x : Table V m k) (S : Finset V) (e : Fin m) :=
  (1 - inside (x e) S) * log (Fintype.card A)

omit [Fintype V] [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem partial_charged (W : Rules A M k) (x : Table V m k) (s : Config M m)
    (S : Finset V) (e) : Charged (partialRules W x s S e) (lost A x S e) := by
  by_cases h : internal S (x e)
  · left
    rw [show partialRules W x s S e = W.test (s e) from by
      funext u; simp [partialRules,h]]
    exact ⟨(W.ue _).single,by simp [lost,inside_mask,keep h]⟩
  exact Or.inr (by simp [lost,inside_mask,drop h])

omit [Fintype A] [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem support_same {g : Switch m k} (h : Respects (d.record x) g) (ht : i < d.T)
    (r : ℝ) (s : Config M m) (W : Rules A M k) (z : V → A) :
    within W (level (d.bid x i) r) (shuffle x g,s) z ↔
      valid (partialRules W x s (level (d.bid x i) r)) (shuffle x g) z := by
  simp only [within,valid,partialRules,internal,h.internal ht]

omit [DecidableEq A] in
theorem read_local (W : Rules A M k) (x : Table V m k) (ht : i < d.T)
    (r : ℝ) (s : Config M m) :
    (orbit (d.record x)).E (fun g => localCount W (level (d.bid x i) r)
      (shuffle x g.val,s)) ≤
      exp (baseline A (Fintype.card V) m +
        d.bill x*log (Fintype.card A) + (∑ e, lost A x (level (d.bid x i) r) e) +
          tariff A d (Fintype.card V) m) := by
  classical
  let S := level (d.bid x i) r
  have he (g : Match (d.record x) (d.record x)) :
      localCount W S (shuffle x g.val,s) =
        restricted (partialRules W x s S) (fun _ => True) (shuffle x g.val) := by
    have hh : Respects (d.record x) g.val := g.property
    simp only [localCount,S,support_same hh ht,restricted,keep trivial,one_mul]
  refine le_trans (le_of_eq ((orbit (d.record x)).eq he)) ?_
  simpa only [zero_pow (show (2:ℕ) ≠ 0 by decide),zero_div,mul_zero,zero_mul,sub_zero]
    using orbit_bound x d _ _ (partial_charged W x s S) (fun _ => True)
      le_rfl (fun z _ => skew_nn z)

omit [DecidableEq A] [Nonempty A] [Nonempty V] [Fintype V] in
theorem lost_sum (A : Type) [Fintype A] (x : Table V m k) (S : Finset V) :
    ∑ e, lost A x S e = ((m:ℝ) - ∑ e, inside (x e) S) * log (Fintype.card A) := by
  simp [lost,← Finset.sum_mul,sum_sub_distrib]

omit [DecidableEq A] [Nonempty A] [Nonempty V] in
theorem local_cancellation (A : Type) [Fintype A]
    (hd : d.bill x ≤ balance x d.b S + d.regret x) :
    baseline A (Fintype.card V) m + d.bill x * log (Fintype.card A) +
      (∑ e, lost A x S e) - baseline A (Fintype.card V) S.card ≤
      ((1-d.b)*Fintype.card V+d.regret x)*log (Fintype.card A) := by
  rw [balance_apply] at hd
  rw [lost_sum]
  have hl := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ S))
    (sub_nonneg.mpr d.hb.2)
  unfold baseline
  linarith only [mul_le_mul_of_nonneg_right hd (log_natCast_nonneg (Fintype.card A)),
    mul_le_mul_of_nonneg_right hl (log_natCast_nonneg (Fintype.card A))]

end
end UE

