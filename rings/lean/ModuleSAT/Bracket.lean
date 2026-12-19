module
public import ModuleSAT.Enclose

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

def certAbove (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (s : ℝ) (n : ℕ) :=
  ∀ z, 0 < lowerD (iid p k) (targets p q k z) s (n+1)

def certBelow (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (t s : ℝ) (n : ℕ) :=
  ∃ z, upperD (iid p k) (targets p q k z) s (n+1) <
    (s-t)*log 2*safety p k (targets p q k z) t (n+1)

theorem certAbove.correct (hc : ∀ z, targets p q k z ≠ ⊥) (hs : 0 ≤ s)
    (h : certAbove p q k s n) : critical p q k < s := by
  by_contra! hh
  obtain ⟨z,hz⟩ := (critical_mem hc).2
  exact (h z).not_ge (((grid_pressure_bounds _ _ hs _).1.trans
    (pressure_mono _ _ hs hh)).trans_eq hz)

theorem certBelow.correct (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (ht : 0 < t) (hs : t < s) (h : certBelow p q k t s n) : t ≤ critical p q k := by
  obtain ⟨z,hz⟩ := h
  exact le_csSup (rates_bounded hc) ⟨ht.le,z,exact_zero_test hk ht hs _ hz⟩

theorem certificate_eventually (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (ht : 0 < t) (hs : t < s) :
    ∀ᶠ n in atTop, certAbove p q k s n ∨ certBelow p q k t s n := by
  rcases lt_or_ge (critical p q k) s with h|h
  · have hh : ∀ᶠ n in atTop, certAbove p q k s n := by
      unfold certAbove
      exact eventually_all.mpr fun z =>
        (grid_pressure_limits _ _ (ht.trans hs).le).1.eventually_const_lt (no_rate hc h z)
    exact hh.mono fun _ he => .inl he
  obtain ⟨z,hz⟩ := (critical_mem hc).2
  have he := le_antisymm ((pressure_mono _ _ (ht.trans hs).le h).trans_eq hz)
    (pressure_nn _ _ (ht.trans hs).le)
  exact (exact_zero_finds (by omega) ht hs he).mono fun _ h => .inr ⟨z,h⟩

def third (a b : ℝ) := (2*a+b)/3

/-- A finite certificate tree. Both choices are allowed if both strict
    tests succeed. Every accepted interval is sound. -/
inductive ThresholdBracket (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) : ℕ → ℝ → ℝ → Prop where
  | start : ThresholdBracket p q k 0 0 (Nat.card G)
  | left {l : ℕ} {a b : ℝ} (h : ThresholdBracket p q k l a b) {n : ℕ}
      (he : certAbove p q k (third b a) n) : ThresholdBracket p q k (l+1) a (third b a)
  | right {l : ℕ} {a b : ℝ} (h : ThresholdBracket p q k l a b) {n : ℕ}
      (he : certBelow p q k (third a b) (third b a) n) : ThresholdBracket p q k (l+1) (third a b) b

theorem ThresholdBracket.geom (hb : ThresholdBracket p q k l a b) :
    0 ≤ a ∧ a < b ∧ b-a = (2/3:ℝ)^l * Nat.card G := by
  induction hb with
  | start => simp [Fintype.card_pos]
  | left _ _ ih | right _ _ ih =>
    rw [pow_succ]
    unfold third
    constructor
    · linarith [ih.1,ih.2.1]
    constructor
    · linarith [ih.2.1]
    linarith [ih.2.2]

theorem ThresholdBracket.sound (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (hb : ThresholdBracket p q k l a b) : critical p q k ∈ Set.Icc a b := by
  induction hb with
  | start =>
    refine ⟨(critical_mem hc).1,(rate_bound hc (critical_mem hc)).trans ?_⟩
    rw [div_le_iff₀ log2_pos,← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := G)))
      (by exact_mod_cast (Nat.lt_two_pow_self (n := Nat.card G)).le)
  | left h he ih =>
    exact ⟨ih.1,(he.correct hc (by unfold third;linarith [h.geom.1,h.geom.2.1])).le⟩
  | right h he ih =>
    exact ⟨he.correct hc hk (by unfold third;linarith [h.geom.1,h.geom.2.1])
      (by unfold third;linarith [h.geom.2.1]),ih.2⟩

end
end ModuleSAT

