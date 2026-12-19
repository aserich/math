module

public import MultiView.Triples

@[expose] public section

/-!
Optimality of the three-index assignment LP. The only feasible-set constraints
are nonnegativity and one unit of mass through each observed row.
-/

namespace MultiView.Three
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def RowSum (z : Triple I → ℝ) (π : Triple I → I) : Prop :=
  ∀ i, (∑ e, if π e = i then z e else 0) = 1

structure Feasible (z : Triple I → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ z e
  first : RowSum z Prod.fst
  second : RowSum z (fun e => e.2.1)
  third : RowSum z (fun e => e.2.2)

def correct (e : Triple I) : Prop := e.1 = e.2.1 ∧ e.1 = e.2.2

instance (e : Triple I) : Decidable (correct e) := by
  unfold correct
  infer_instance

/-- The ground truth after relabeling the observations in all three views. -/
def identityPlan (e : Triple I) : ℝ := if correct e then 1 else 0

theorem identity_feasible : Feasible (identityPlan (I := I)) := by
  refine ⟨fun e => by unfold identityPlan; split <;> simp, ?_, ?_, ?_⟩
  all_goals
    intro i
    rw [sum_eq_single_of_mem (i,i,i) (mem_univ _)]
    · simp [identityPlan, correct]
    · intro e _ hne
      unfold identityPlan
      split_ifs <;> first | rfl | (exfalso; unfold correct at *; grind)

theorem RowSum.eval {z : Triple I → ℝ} {π : Triple I → I}
    (hz : RowSum z π) (x : I → ℝ) : ∑ e, z e * x (π e) = ∑ i, x i := by
  calc
    _ = ∑ e, ∑ i, (if π e = i then z e else 0) * x i := by
      simp [ite_mul]
    _ = ∑ i, (∑ e, if π e = i then z e else 0) * x i := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by simp [hz _]

def objective (W : Tables I) (z : Triple I → ℝ) : ℝ := ∑ e, z e * weight W e
def baseline (W : Tables I) : ℝ := ∑ i, weight W (i,i,i)

theorem identity_score (W : Tables I) : objective W identityPlan = baseline W := by
  unfold objective baseline
  rw [← identity_feasible.first.eval (fun i => weight W (i,i,i))]
  apply sum_congr rfl
  rintro ⟨a,b,d⟩ _
  simp only [identityPlan, correct]
  split <;> grind

def wrong (z : Triple I → ℝ) : ℝ :=
  ∑ e, if correct e then 0 else z e

theorem Feasible.wrong_nonneg {z : Triple I → ℝ} (hz : Feasible z) : 0 ≤ wrong z := by
  exact sum_nonneg fun e _ => by split <;> simp [hz.nonneg]

theorem Feasible.eq_of_zero {z : Triple I → ℝ} (hz : Feasible z) (h0 : wrong z = 0) :
    z = identityPlan := by
  have bad (e : Triple I) (h : ¬ correct e) : z e = 0 := by
    have hb := single_le_sum (s := univ) (f := fun e => if correct e then 0 else z e)
      (fun e _ => by split <;> simp [hz.nonneg]) (mem_univ e)
    rw [ite_eq_right h] at hb
    exact le_antisymm (le_trans hb h0.le) (hz.nonneg _)
  funext e
  unfold identityPlan
  by_cases h : correct e
  · rw [ite_eq_left h]
    have he := hz.first e.1
    rw [sum_eq_single_of_mem e (mem_univ _)] at he
    · simpa using he
    · intro f _ hfe
      split
      · apply bad
        unfold correct at *
        grind
      · rfl
  · exact (bad e h).trans (ite_eq_right h).symm

theorem Feasible.wrong_pos {z : Triple I → ℝ} (hz : Feasible z) (hne : z ≠ identityPlan) :
    0 < wrong z :=
  lt_of_le_of_ne hz.wrong_nonneg (fun h => hne (hz.eq_of_zero h.symm))


variable (W : Tables I) (c : I → ℝ)

def potential (z : Triple I → ℝ) (t : ℕ) : ℝ :=
  ∑ e, z e * H W c t e

theorem potential_upper {L : ℝ} {z : Triple I → ℝ}
    (hz : Feasible z) {t : ℕ} (bound : ∀ e, H W c t e ≤ c e.1)
    (upper : ∀ i, c i ≤ L) :
    potential W c z t ≤ wrong z * L := by
  unfold potential wrong
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  split
  · next he =>
      rcases e with ⟨a,b,d⟩
      change a = b ∧ a = d at he
      obtain ⟨rfl, rfl⟩ := he
      simp [H_diag]
  · exact mul_le_mul_of_nonneg_left (le_trans (bound e) (upper _)) (hz.nonneg _)

/-- Integrate the price inequality against arbitrary nonnegative real LP mass. -/
theorem one_step {δ : ℝ} (hd : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (loss : ∀ i, Losses (W.ab i i) (W.ac i i) (W.bc i i) (c i) δ)
    {z : Triple I → ℝ} (hz : Feasible z)
    (t : ℕ) (bound : ∀ e, H W c t e ≤ c e.1) :
    objective W z + potential W c z t - potential W c z (t+1) + wrong z * δ ≤ baseline W := by
  choose x y v hp using row_prices W c (H W c t) hd hc bound loss
  have hstep (e : Triple I) :
      z e * weight W e + z e * H W c t e - z e * H W c (t+1) e +
        (if correct e then 0 else z e) * δ ≤
      z e * (x e.1 + δ) + z e * y e.2.1 + z e * v e.2.2 := by
    rcases e with ⟨a,b,d⟩
    rw [H_succ]
    have hpw := pointwise W c _ (H_diag W c t) x y v δ hp a b d
    have hmul := mul_le_mul_of_nonneg_left hpw (hz.nonneg (a,b,d))
    simp only [correct]
    split_ifs at * <;> linarith only [hmul]
  have hs := sum_le_sum (s := univ) fun e _ => hstep e
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul] at hs
  rw [hz.first.eval (fun i => x i + δ), hz.second.eval y, hz.third.eval v] at hs
  apply le_trans hs
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (s := univ) fun i _ => by
    simp only [weight]
    linarith [(hp i).total]

/-- The deterministic recovery theorem, with quantitative margin. -/
theorem assignment_gap {L δ : ℝ} {r M : ℕ} (hd : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (upper : ∀ i, c i ≤ L)
    (hw : ∀ p, 0 ≤ falseWeight W p)
    (hb : LocalBudget ends (falseWeight W) c M) (hM : 3^r ≤ M)
    (loss : ∀ i, Losses (W.ab i i) (W.ac i i) (W.bc i i) (c i) δ)
    {z : Triple I → ℝ} (hz : Feasible z) :
    (r : ℝ) * (objective W z - objective W identityPlan + wrong z * δ) ≤ wrong z * L := by
  rw [identity_score]
  have bound (t : ℕ) (ht : t ≤ r) :=
    H_upper W c hw hb t ((Nat.pow_le_pow_right (by decide : 0 < 3) ht).trans hM)
  have telescope (t : ℕ) (ht : t ≤ r) :
      (t : ℝ) * (objective W z - baseline W + wrong z * δ) ≤ potential W c z t := by
    induction t with
    | zero => simp [potential, H, Arena.value]
    | succ t ih =>
      have htr : t ≤ r := Nat.le_of_succ_le ht
      have hs := one_step W c hd hc loss hz t (bound t htr)
      rw [Nat.cast_succ]
      linarith only [ih htr, hs]
  exact (telescope r le_rfl).trans (potential_upper W c hz (bound r le_rfl) upper)

/-- Strict inequality versus every other feasible matching, fractional or integral. -/
theorem unique_assignment {L δ : ℝ} {r M : ℕ} (hd : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (upper : ∀ i, c i ≤ L)
    (hw : ∀ p, 0 ≤ falseWeight W p)
    (hb : LocalBudget ends (falseWeight W) c M) (hM : 3^r ≤ M)
    (margin : L < (r : ℝ)*δ)
    (loss : ∀ i, Losses (W.ab i i) (W.ac i i) (W.bc i i) (c i) δ)
    {z : Triple I → ℝ} (hz : Feasible z) (wrongPlan : z ≠ identityPlan) :
    objective W z < objective W identityPlan := by
  have hg := assignment_gap W c hd hc upper hw hb hM loss hz
  have hs := mul_lt_mul_of_pos_left margin (hz.wrong_pos wrongPlan)
  by_contra! he
  have hle := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) r)
  linarith only [hs, hg, hle]

end
end MultiView.Three
