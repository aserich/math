module
public import UE.PartialRejection

@[expose] public section
namespace UE.Partial
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}

variable {d : Market k} {i : ℕ}

def miss (W : Rules A M k) (p t : ℝ) (l : ℕ) (X : Sample V M m k) :=
  chance (game W V l) fun Y => ¬rigid W p t (join X Y)

omit [DecidableEq V] [Fintype A] [Nonempty A] in
theorem rigid_formula (W : Rules A M k) (V : Type) [Fintype V] [Nonempty V]
    (p t : ℝ) (m l : ℕ) :
    chance (game W V (m+l)) (fun X => ¬rigid W p t X) =
    (game W V m).E (miss W p t l) := by
  rw [chance,game_append]
  rfl

theorem expose (h : FailsTest W p t a) (l : ℕ) (s : Config M m)
    (ht : i < d.T) (hs : p*Fintype.card V ≤ ((level (d.bid x i) r).card:ℝ))
    (hd : d.bill x ≤ balance x d.b (level (d.bid x i) r) + d.regret x) :
    (orbit (d.record x)).E (fun g => miss W p t l (shuffle x g.val,s)) ≤
      exp (((1-d.b)*Fintype.card V+d.regret x)*log (Fintype.card A) +
        tariff A d (Fintype.card V) m - a*l) := by
  have he (g : Match (d.record x) (d.record x)) :=
    fails_estimate h hs (shuffle x g.val,s) l
  refine ((orbit (d.record x)).mono he).trans ?_
  rw [Dist.right]
  let S := level (d.bid x i) r
  let P (e : Fin m) := W.test (s e)
  have heq (y : Table V m k) :
      localCount W S (y,s) = internalSolutions P y S * exp (baseline A (Fintype.card V) S.card) := by
    rw [← internal_extensions]
    simp only [restricted,keep trivial,one_mul]
    rfl
  change (orbit (d.record x)).E (fun g => localCount W S (shuffle x g.val,s)) * _ ≤ _
  simp_rw [heq]
  rw [Dist.right,mul_assoc,← exp_add]
  have hl := level_cancellation P (fun e => W.unique (s e)) x ht r hd
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hc := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ S))
    (sub_nonneg.mpr d.hb.2)
  unfold S at hc
  linarith only [mul_le_mul_of_nonneg_right hc (log_natCast_nonneg (Fintype.card A))]

theorem expose_good (h : FailsTest W p t a) (l : ℕ) (s : Config M m)
    (hb : d.b < 1)
    (hl : (1-d.b)*p*Fintype.card V+d.regret x ≤ lead d.b x)
    (hq : exp (((1-d.b)*Fintype.card V+d.regret x)*log (Fintype.card A) +
        tariff A d (Fintype.card V) m - a*l) ≤ ε) :
    (orbit (d.record x)).E (fun g => miss W p t l (shuffle x g.val,s)) ≤ ε := by
  obtain ⟨i,hi,r,_,hu⟩ := d.cut x
  have hs : p*Fintype.card V ≤ ((level (d.bid x i) r).card:ℝ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    linarith only [hl,d.lead_size x _ hu]
  exact (expose h l s hi hs hu).trans hq

theorem expose_average (h : FailsTest W p t a) (d : Market k) (hb : d.b < 1)
    (he : 0 ≤ ε) (l : ℕ) (G : Table V m k → Prop)
    (hl : ∀ x, G x → (1-d.b)*p*Fintype.card V+d.regret x ≤ lead d.b x)
    (hq : ∀ x, G x → exp (((1-d.b)*Fintype.card V+d.regret x)*log (Fintype.card A) +
        tariff A d (Fintype.card V) m - a*l) ≤ ε) :
    chance (game W V (m+l)) (fun X => ¬rigid W p t X) ≤
      chance (draw V k m) (fun x => ¬G x) + ε := by
  rw [rigid_formula,game,Dist.prod_E,orbit_average d,chance,← (draw V k m).const ε,← Dist.add]
  apply Dist.mono
  intro x
  rw [Dist.swap]
  refine le_trans (Dist.mono _ ?_) (le_of_eq (Dist.const _ _))
  intro s
  by_cases hx : G x
  · rw [drop (not_not.mpr hx),zero_add]
    exact expose_good h l s hb (hl x hx) (hq x hx)
  rw [keep hx]
  exact le_trans ((Dist.mono _ fun _ => chance_le _ _).trans_eq (Dist.const _ _))
    (le_add_of_nonneg_right he)

end
end UE.Partial
