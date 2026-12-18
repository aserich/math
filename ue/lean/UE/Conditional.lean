module
public import UE.Counts
public import UE.Acceptance

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {V E J S C A : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype S]
  [Fintype C] [Fintype A] [DecidableEq V] [DecidableEq E] [DecidableEq J]
  [DecidableEq S] [DecidableEq C] [DecidableEq A] [Nonempty A]

def leftLabel (v : S → V) (c : S → C) (x : V → A) (s : S) : C × A := (c s, x (v s))

def rightLabel (d : E × J → C) (y : E → J → A) (p : E × J) : C × A :=
    (d p, y p.1 p.2)

def leftSet (v : S → V) (c : S → C) (n : A → ℕ) (m : C × A → ℕ) : Finset (V → A) := by
  classical
  exact Finset.univ.filter fun x => Counts x n ∧ Counts (leftLabel v c x) m

def rightSet (d : E × J → C) (P : E → (J → A) → Prop) (m : C × A → ℕ) :
    Finset (E → J → A) := by
  classical
  exact Finset.univ.filter fun y => (∀ e, P e (y e)) ∧ Counts (rightLabel d y) m

/-- The number of triples consisting of a variable assignment, a satisfying
    tuple labeling and a compatible matching, divided by all within-class
    wirings. For each matching and assignment the tuple labeling is forced. -/
def contribution (v : S → V) (c : S → C) (d : E × J → C)
    (P : E → (J → A) → Prop) (n : A → ℕ) (m : C × A → ℕ) : ℝ :=
  ∑ x : ↥(leftSet v c n m), ∑ y : ↥(rightSet d P m),
    (Fintype.card (Match (rightLabel d y.val) (leftLabel v c x.val)) : ℝ) /
       Fintype.card (Match d c)

/-- The complete finite conditional bound, with exact combinatorial inputs.
    The current color counts m and n are fixed. No independence between
    coordinates of a tuple of colors is assumed. -/
theorem conditional (v : S → V) (c : S → C) (d : E × J → C) (w : C → ℝ)
    (hw : ∀ a, 0 ≤ w a) (unitw : ∀ e, ∑ j, w (d (e,j)) = 1)
    (wiring : Match d c) (b : ℝ) (hb : b ≤ 1)
    (P : E → (J → A) → Prop) (fee : E → ℝ) (h : ∀ e, Charged (P e) (fee e))
    (n : A → ℕ) (m : C × A → ℕ) (ht : total n = Fintype.card V) :
    contribution v c d P n m ≤
       exp (((Fintype.card V : ℝ) - Fintype.card E) * log (Fintype.card A)
         - (1-b) * deficit n + excess v c w b * log (Fintype.card A)
         + (1-b) * Fintype.card A + (∑ j : C, error (fun a => m (j,a))) + ∑ e, fee e) := by
  let U := ↥(leftSet v c n m)
  let B := ↥(rightSet d P m)
  have left (x : U) : Counts x.val n ∧ Counts (leftLabel v c x.val) m := by
    have hx := x.property
    simp only [leftSet, mem_filter] at hx
    exact hx.2
  have right (y : B) : (∀ e, P e (y.val e)) ∧ Counts (rightLabel d y.val) m := by
    have hy := y.property
    simp only [rightSet, mem_filter] at hy
    exact hy.2
  have hwire (f : C → ℝ) : ∑ s, f (c s) = ∑ p, f (d p) := by
    rw [← wiring.val.sum_comp (fun s => f (c s))]
    simp_rw [wiring.property]
  have he (x : U) (y : B) :
      (Fintype.card (Match (rightLabel d y.val) (leftLabel v c x.val)) : ℝ) /
        Fintype.card (Match d c) = wiringRatio m :=
    compatible (right y).2 (left x).2
  unfold contribution
  simp_rw [he, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc]
  exact allocation v c d w hw unitw hwire b hb P fee h
    (fun x : U => x.val) (fun y : B => y.val)
    Subtype.val_injective Subtype.val_injective (fun y => (right y).1)
    n m ht (fun x => (left x).1) (fun x => (left x).2) (fun y => (right y).2)

end
end UE

