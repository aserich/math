module
public import Profiles.Plan

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z W P R : Type}

variable [Fintype Q] {a : X → Owner T Q b} {r : Y → Check T Q b}
  {a' : Z → Owner T Q b} {r' : W → Check T Q b} {t : S → T} {u : R → T}

namespace Plan
variable [Fintype I] [Fintype J] [Fintype R]
  (P₀ : Plan a r t) (P₁ : Plan a' r' u) (v : Match a a' I) (w : Match r r' J)
  {e : Deck t} {e' : Deck u} {f g : Includes t u}

def included : Pins (Owner.toSlots ∘ a ∘ v.left) ↪ S :=
  (onPins v.left (fun _ => rfl)).trans P₀.vars.number.toEmbedding

def testList (e' : Deck u) (g : Includes t u) : Pins (Check.toSlots ∘ r ∘ w.left) ↪ R :=
  ((onPins w.left (fun _ => rfl)).trans P₀.rows.number.toEmbedding).trans
    (g.use.trans e'.val.toEmbedding)

omit [Fintype I] [Fintype J] [Fintype R] in
theorem agree
    (hv : ∀ i j k, (k : Fin (a' (v.right i)).degree).val = (j : Fin (a (v.left i)).degree).val →
      f.use (P₀.vars.number ⟨v.left i,j⟩) = P₁.vars.number ⟨v.right i,k⟩)
    (hw : ∀ i j k, (k : Fin (r' (w.right i)).degree).val = (j : Fin (r (w.left i)).degree).val →
      g.use (P₀.rows.number ⟨w.left i,j⟩) = P₁.rows.number ⟨w.right i,k⟩)
    (h : ∀ x y, e'.val (g.use x) = f.use y → e.val x = y)
    (j : J) (i : Fin (r (w.left j)).degree) (z : Pins (Owner.toSlots ∘ a ∘ v.left))
    (hz : P₀.testList w e' g ⟨j,i⟩ = f.use (P₀.included v z)) :
    ∃ x, P₀.places e (w.left j) i = v.left x ∧
      ∀ l : Fin (r' (w.right j)).degree, l.val = i.val → P₁.places e' (w.right j) l = v.right x := by
  obtain ⟨x,k⟩ := z
  change e'.val (g.use (P₀.rows.number ⟨w.left j,i⟩)) =
    f.use (P₀.vars.number ⟨v.left x,k⟩) at hz
  refine ⟨x,?_,?_⟩
  · rw [places,h _ _ hz,Names.owns]
  · intro l hl
    have hh := hv x k (Fin.cast (congrArg (fun z : Owner T Q b => z.degree) (v.eq x)) k) rfl
    rw [places,← hw _ _ _ hl,hz,hh,Names.owns]

theorem kept
    (hv : ∀ i j k, (k : Fin (a' (v.right i)).degree).val = (j : Fin (a (v.left i)).degree).val →
      f.use (P₀.vars.number ⟨v.left i,j⟩) = P₁.vars.number ⟨v.right i,k⟩)
    (hw : ∀ i j k, (k : Fin (r' (w.right i)).degree).val = (j : Fin (r (w.left i)).degree).val →
      g.use (P₀.rows.number ⟨w.left i,j⟩) = P₁.rows.number ⟨w.right i,k⟩)
    (h : ∀ x y, e'.val (g.use x) = f.use y → e.val x = y) :
    ∃ B : Finset J,
      (Fintype.card J:ℝ) - B.card ≤ Fintype.card R - ∑ i, ((a (v.left i)).degree:ℝ) ∧
        ∀ j ∈ B, ∀ i, ∃ x, P₀.places e (w.left j) i = v.left x ∧
          ∀ l : Fin (r' (w.right j)).degree, l.val = i.val →
            P₁.places e' (w.right j) l = v.right x := by
  let p := (P₀.included v).trans f.use
  obtain ⟨B,hB,hk⟩ := prune p (fun j => (r (w.left j)).degree) (P₀.testList w e' g)
  refine ⟨B,?_,fun j hj i => ?_⟩
  · have hs : Fintype.card (Pins (Owner.toSlots ∘ a ∘ v.left)) =
        ∑ i, (a (v.left i)).degree := by simp [Pins,Fintype.card_sigma]
    have hn := Fintype.card_le_of_injective _ p.injective
    simp only [hs] at hB hn
    rw [← Nat.cast_sum]
    have hr : Fintype.card J + (∑ i, (a (v.left i)).degree) ≤
        Fintype.card R + B.card := by omega
    have hc := Nat.cast_le (α := ℝ) |>.mpr hr
    rw [Nat.cast_add,Nat.cast_add] at hc
    linarith
  · obtain ⟨z,hz⟩ := hk _ hj i
    exact P₀.agree P₁ v w hv hw h _ _ z hz

end Plan

end
end Profiles

