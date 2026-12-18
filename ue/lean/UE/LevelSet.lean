module
public import UE.ExactProfile

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty V] [Nonempty A]
  {x : Table V m k} {S : Finset V} {d : Market k}

/-- No labels are assigned outside the set S. -/
def internalSolutions (P : Fin m → Row A k → Prop) (x : Table V m k) (S : Finset V) :=
  ∑ z : ↥S → A, mask (∀ e, ∀ h : internal S (x e), P e (fun j => z ⟨x e j,h j⟩))

def activeOn (P : Fin m → Row A k → Prop) (x : Table V m k) (S : Finset V) :=
  fun e u => internal S (x e) → P e u

omit [Nonempty V] in
theorem internal_extensions (P : Fin m → Row A k → Prop) (x : Table V m k) (S : Finset V) :
    restricted (activeOn P x S) (fun _ => True) x =
      internalSolutions P x S * exp (baseline A (Fintype.card V) S.card) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => A)
  let F (z : ↥S → A) := mask (∀ i, ∀ h : internal S (x i), P i (fun j => z ⟨x i j,h j⟩))
  have ch : Fintype.card {v // v ∉ S} = Fintype.card V - S.card := by
    simp
  have he : restricted (activeOn P x S) (fun _ => True) x =
      ∑ z, F (e z).1 := by
    simp only [restricted,keep trivial,one_mul]
    rfl
  rw [he,e.sum_comp (fun y => F y.1),Fintype.sum_prod_type,baseline,
    ← Nat.cast_sub (card_le_univ _),exp_nat_mul,exp_log (by positivity)]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,ch,← Finset.mul_sum,
    Nat.cast_pow]
  exact mul_comm _ _

omit [Nonempty A] [Nonempty V] [Fintype V] in
theorem charge_active (P : Fin m → Row A k → Prop) (hp : ∀ i, Single (P i))
    (x : Table V m k) (S : Finset V) (e) : Charged (activeOn P x S e) (lost A x S e) := by
  by_cases h : internal S (x e)
  · left
    rw [show activeOn P x S e = P e from by funext u; simp [activeOn,h]]
    exact ⟨hp _,by simp [lost,inside_mask,keep h]⟩
  exact Or.inr (by simp [lost,inside_mask,drop h])

theorem level_count (P : Fin m → Row A k → Prop) (hp : ∀ i, Single (P i))
    (x : Table V m k) (ht : j < d.T) (r : ℝ) :
    let S := level (d.bid x j) r
    (orbit (d.record x)).E (fun g => internalSolutions P (shuffle x g.val) S) ≤
      exp (((S.card:ℝ) - ∑ e, inside (x e) S + d.bill x) * log (Fintype.card A) +
        tariff A d (Fintype.card V) m) := by
  classical
  intro S
  let L := baseline A (Fintype.card V) S.card
  have he (g : Match (d.record x) (d.record x)) :
      internalSolutions P (shuffle x g.val) S * exp L =
      restricted (activeOn P x S) (fun _ => True) (shuffle x g.val) := by
    have hh : Respects (d.record x) g.val := g.property
    rw [show L = baseline A (Fintype.card V) S.card from rfl,← internal_extensions]
    have ho : activeOn P (shuffle x g.val) S = activeOn P x S := by
      funext i u
      simp only [activeOn,S,internal,hh.internal ht]
    rw [ho]
  apply le_of_mul_le_mul_right _ (exp_pos L)
  rw [← Dist.right,Dist.eq _ he,← exp_add]
  refine (orbit_bound x d _ _ (charge_active P hp x S) (fun _ => True)
      le_rfl (fun z _ => skew_nn z)).trans_eq ?_
  rw [lost_sum]
  unfold L baseline
  congr 1
  ring

/-- Corollary 14: the factor in front of (1-b) is the size of the
selected set itself. This does not require predicates to be total. -/
theorem level_cancellation (P : Fin m → Row A k → Prop) (hp : ∀ i, Single (P i))
    (x : Table V m k) (ht : j < d.T) (r : ℝ)
    (hd : d.bill x ≤ balance x d.b (level (d.bid x j) r) + d.regret x) :
    let S := level (d.bid x j) r
    (orbit (d.record x)).E (fun g => internalSolutions P (shuffle x g.val) S) ≤
      exp (((1-d.b)*S.card + d.regret x)*log (Fintype.card A) + tariff A d (Fintype.card V) m) := by
  intro S
  refine (level_count P hp x ht r).trans (exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)) le_rfl))
  rw [balance_apply] at hd
  linarith only [hd]

end
end UE
