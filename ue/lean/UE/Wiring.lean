module
public import UE.Fee
public import UE.Variable

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {V E J S C A : Type}
  [Fintype V] [Fintype E] [Fintype J] [Fintype S] [Fintype A]

/-- Counts without indicator notation. Testing on point indicators gives the
    usual count equations. -/
def Counts {I B : Type} [Fintype I] [Fintype B] (x : I → B) (n : B → ℕ) : Prop :=
  ∀ f : B → ℝ, ∑ i, f (x i) = ∑ a, (n a : ℝ) * f a

def load [DecidableEq V] (v : S → V) (c : S → C) (w : C → ℝ) (i : V) :=
  ∑ s : {s // v s = i}, w (c s.val)

def excess [DecidableEq V] (v : S → V) (c : S → C) (w : C → ℝ) (b : ℝ) :=
  ∑ i, max (load v c w i - b) 0

/-- The sum of loads uses only the transcript counts and one unit per edge. -/
theorem loadSum [DecidableEq V] (v : S → V) (c : S → C) (d : E × J → C)
    (w : C → ℝ) (unitw : ∀ e : E, ∑ j : J, w (d (e,j)) = 1)
    (matchw : ∀ f : C → ℝ, ∑ s, f (c s) = ∑ p, f (d p)) :
    ∑ i, load v c w i = (Fintype.card E : ℝ) := by
  unfold load
  rw [Fintype.sum_fiberwise v (fun s => w (c s)), matchw, Fintype.sum_prod_type]
  simp [unitw]

theorem totalPad [DecidableEq V] (v : S → V) (c : S → C) (d : E × J → C)
    (w : C → ℝ) (unitw : ∀ e : E, ∑ j : J, w (d (e,j)) = 1)
    (matchw : ∀ f : C → ℝ, ∑ s, f (c s) = ∑ p, f (d p)) (b : ℝ) :
    ∑ i, pad b (load v c w i) =
       Fintype.card V * b - (Fintype.card E : ℝ) + excess v c w b := by
  simp_rw [pad_id, sum_add_distrib, sum_sub_distrib]
  rw [loadSum v c d w unitw matchw]
  simp [excess]

theorem leftCode [Nonempty A] [DecidableEq V] (v : S → V) (c : S → C)
    (w : C → ℝ) (hw : ∀ a, 0 ≤ w a)
    (g : A → ℝ) (hg : Code g) (r : C → A → ℝ) (hr : ∀ j, Code (r j))
    (b : ℝ) (hb : b ≤ 1) :
    Code (fun x : V → A =>
      (1-b) * ∑ i, g (x i) + (∑ i, pad b (load v c w i)) * log (Fintype.card A) +
        ∑ s, w (c s) * r (c s) (x (v s))) := by
  let f (i : V) (a : A) := (1-b) * g a + pad b (load v c w i) * log (Fintype.card A)
             + ∑ s : {s // v s = i}, w (c s.val) * r (c s.val) a
  have hf : ∀ i, Code (f i) := by
    intro i
    exact siteCode (fun s : {s // v s = i} => r (c s.val))
       (fun s => w (c s.val)) (fun s => hr _) (fun s => hw _) g hg b hb
  refine (productCode (D := fun _ : V => A) f hf).mono ?_
  intro x
  unfold f
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.sum_fiberwise v (fun s => w (c s) * r (c s) (x (v s)))]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    sum_le_sum fun s _ => by simp only [s.property, le_refl])

theorem rightCode [Nonempty A] [DecidableEq E] [DecidableEq J] (d : E × J → C) (w : C → ℝ)
    (hw : ∀ a, 0 ≤ w a) (unitw : ∀ e : E, ∑ j : J, w (d (e,j)) = 1)
    (r : C → A → ℝ) (hr : ∀ j, Code (r j))
    (P : E → (J → A) → Prop) [∀ e, DecidablePred (P e)] (fee : E → ℝ) (h : ∀ e, Charged (P e) (fee e)) :
    Code (fun y : ∀ e, Subtype (P e) =>
      (∑ p : E × J, (1-w (d p)) * r (d p) ((y p.1).val p.2)) + ∑ e, fee e) := by
  let f (e : E) (y : Subtype (P e)) :=
    (∑ j, (1-w (d (e,j))) * r (d (e,j)) (y.val j)) + fee e
  have hf : ∀ e, Code (f e) := fun e =>
    feeCode (P e) (fee e) (h e) (fun j => r (d (e,j))) (fun _ => hr _)
      (fun j => w (d (e,j))) (fun _ => hw _) (unitw e)
  refine (productCode f hf).mono (fun y => ?_)
  rw [Fintype.sum_prod_type, ← sum_add_distrib]

end
end UE

