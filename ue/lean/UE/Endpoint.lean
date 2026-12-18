module
public import UE.Wiring

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {V E J S C A : Type}
  [Fintype V] [Fintype E] [Fintype J] [Fintype S] [Fintype C] [Fintype A]
  [DecidableEq V] [DecidableEq E] [DecidableEq J] [Nonempty A]

/-- Bound the product of the numbers of variable and slot assignments
    for a single pair of profiles. The inputs U and B encode arbitrary subsets
    of assignments, with no symmetry assumption. -/
theorem profiles {U B : Type} [Fintype U] [Fintype B]
    (v : S → V) (c : S → C) (d : E × J → C) (w : C → ℝ)
    (hw : ∀ a, 0 ≤ w a) (unitw : ∀ e, ∑ j, w (d (e,j)) = 1)
    (matchw : ∀ f : C → ℝ, ∑ s, f (c s) = ∑ p, f (d p))
    (g : A → ℝ) (hg : Code g) (r : C → A → ℝ) (hr : ∀ j, Code (r j))
    (b : ℝ) (hb : b ≤ 1)
    (P : E → (J → A) → Prop) (fee : E → ℝ) (h : ∀ e, Charged (P e) (fee e))
    (X : U → V → A) (Y : B → E → J → A)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (ok : ∀ y e, P e (Y y e))
    (n : A → ℕ) (m : C × A → ℕ)
    (hX : ∀ x, Counts (X x) n)
    (hm : ∀ x, Counts (fun s => (c s, X x (v s))) m)
    (hY : ∀ y, Counts (fun p : E × J => (d p, Y y p.1 p.2)) m) :
    (Fintype.card U : ℝ) * Fintype.card B ≤
      exp ((1-b) * (∑ a, (n a : ℝ) * g a) +
        (Fintype.card V * b - (Fintype.card E : ℝ) + excess v c w b) *
          log (Fintype.card A) +
        (∑ p : C × A, (m p : ℝ) * r p.1 p.2) + ∑ e, fee e) := by
  classical
  let YY (y : B) (e : E) : Subtype (P e) := ⟨Y y e, ok y e⟩
  have hYY : Function.Injective YY := fun y z he =>
    hy (funext fun e => congrArg Subtype.val (congrFun he e))
  have hL := (leftCode v c w hw g hg r hr b hb).restrict X hx
  have hR := (rightCode d w hw unitw r hr P fee h).restrict YY hYY
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  apply (hL.pair hR).cardBound
  rintro ⟨x, y⟩
  dsimp only [YY]
  rw [hX x g, totalPad v c d w unitw matchw,
    hm x (fun p => w p.1 * r p.1 p.2),
    hY y (fun p => (1-w p.1) * r p.1 p.2),
    ← add_assoc, add_assoc _ (∑ p : C × A, (m p : ℝ) * (w p.1 * r p.1 p.2)) _, ← sum_add_distrib]
  apply add_le_add_left
  exact add_le_add le_rfl (sum_le_sum fun p _ => by ring_nf; exact le_rfl)

end
end UE

