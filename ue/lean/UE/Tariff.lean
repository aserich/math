module
public import UE.Deviation

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}
variable {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
  {z : V → A} {d : Market k} {r' : Link m k → C} {P : Fin m → Row A k → Prop}

def ceilingCost (q h n m k : ℕ) :=
  (q:ℝ) + h*(q*(2 + log (((m*k:ℕ):ℝ)+1))) +
    (q*log ((n:ℝ)+1) + h*q*log (((m*k:ℕ):ℝ)+1))

def tariff (A : Type) [Fintype A] (d : Market k) (n m : ℕ) :=
  ceilingCost (Fintype.card A) (Fintype.card d.Color) n m k

def baseline (A : Type) [Fintype A] (n m : ℕ) :=
  ((n:ℝ) - m)*log (Fintype.card A)

abbrev Keys (V C A : Type) [Fintype V] (m k : ℕ) :=
  Bin V A × Bin (Link m k) (C × A)

omit [DecidableEq V] in
theorem key_cost (V C A : Type) [Fintype V] [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] (m k : ℕ) :
    (Fintype.card (Keys V C A m k):ℝ) =
      exp (Fintype.card A*log ((Fintype.card V:ℝ)+1) +
        Fintype.card C*Fintype.card A*log (((m*k:ℕ):ℝ)+1)) := by
  rw [Fintype.card_prod,Nat.cast_mul,bin_card,bin_card,← exp_add]
  simp [Link,Fintype.card_prod]

omit [DecidableEq V] [Fintype V] in
theorem error_limit (c : Link m k → C) (x : Table V m k) (z : V → A) :
    (∑ i, error (fun a => hist (colored x c z) (i,a))) ≤
      Fintype.card C * (Fintype.card A*(2+log (((m*k:ℕ):ℝ)+1))) := by
  have hh (i : C) : total (fun a => hist (colored x c z) (i,a)) ≤ m*k := by
    have hu := single_le_sum (f := fun i => ∑ a, hist (colored x c z) (i,a))
      (s := univ) (fun i _ => Nat.zero_le _) (mem_univ i)
    have he := hist_total (colored x c z)
    rw [total,Fintype.sum_prod_type] at he
    exact hu.trans_eq (he.trans (by simp [Link]))
  have he (i) : error (fun a => hist (colored x c z) (i,a)) ≤
      Fintype.card A*(2+log (((m*k:ℕ):ℝ)+1)) := by
    unfold error
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr (hh i)) _)) _) (by positivity)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => he i)

variable [Nonempty A] [Nonempty V]

def restricted (P : Fin m → Row A k → Prop) (F : (V → A) → Prop) (x : Table V m k) :=
  ∑ z, mask (F z) * mask (valid P x z)

theorem slice_estimate (x : Table V m k) (d : Market k)
    (P : Fin m → Row A k → Prop) (fee : Fin m → ℝ)
    (hp : ∀ e, Charged (P e) (fee e)) (z : V → A)
    (hs : 0 ≤ s) (hz : s ≤ skew z) :
    (∑ u ∈ univ.filter (fun u => profile x (d.record x) u = profile x (d.record x) z),
      chance (orbit (d.record x)) fun g => valid P (shuffle x g.val) u) ≤
    exp (baseline A (Fintype.card V) m - (1-d.b)*(s^2/4)*Fintype.card V +
      d.bill x*log (Fintype.card A) + ∑ e, fee e +
      ((Fintype.card A:ℝ)+Fintype.card d.Color*(Fintype.card A*(2+log (((m*k:ℕ):ℝ)+1))))) := by
  have hh := conditional (flat x) (d.record x) (d.record x) d.weight
    d.weight_nn (d.weight_one x) (idMatch _) d.b d.hb.2 P fee hp
    (hist z) (hist (colored x (d.record x) z)) (hist_total _)
  rw [d.excess_eq,Fintype.card_fin] at hh
  refine (profile_sum _ _ _ _).trans (hh.trans (exp_le_exp.mpr ?_))
  have hl : s^2 / 4 * Fintype.card V ≤ deficit (hist z) :=
    le_trans (by gcongr) (deficit_lower z)
  have he := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr d.hb.2)
  unfold baseline
  linarith only [he,error_limit (d.record x) x z,
    mul_nonneg d.hb.1 (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]


/-- Conditional count with arbitrary predicates on inactive clauses. Only
the alphabet, arity and the fixed pricing schedule enter the error term. -/
theorem orbit_bound (x : Table V m k) (d : Market k)
    (P : Fin m → Row A k → Prop) (fee : Fin m → ℝ)
    (hp : ∀ e, Charged (P e) (fee e)) (F : (V → A) → Prop)
    (hs : 0 ≤ s) (hF : ∀ z, F z → s ≤ skew z) :
    (orbit (d.record x)).E (fun g => restricted P F (shuffle x g.val)) ≤
      exp (baseline A (Fintype.card V) m - (1-d.b)*(s^2/4)*Fintype.card V +
        d.bill x*log (Fintype.card A) + (∑ e, fee e) + tariff A d (Fintype.card V) m) := by
  let R (u : V → A) := chance (orbit (d.record x)) fun g => valid P (shuffle x g.val) u
  have he := categories (profile x (d.record x)) F R (fun _ => chance_nn _ _)
    (exp_pos _).le (fun z hz => slice_estimate x d P fee hp z hs (hF z hz))
  have hi : (orbit (d.record x)).E (fun g => restricted P F (shuffle x g.val)) =
       ∑ z, mask (F z) * R z := by
    simp only [restricted,Dist.sum,Dist.left,R,chance]
  rw [hi]
  refine he.trans_eq ?_
  rw [key_cost,← exp_add]
  unfold tariff ceilingCost
  congr 1
  ring

end
end UE

