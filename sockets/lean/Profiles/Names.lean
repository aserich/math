module
public import Profiles.Compare

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z W P R : Type}

abbrev Pins (d : X → Slots T) := Σ x, Fin (d x).degree
def colors (d : X → Slots T) (z : Pins d) := (d z.1).tag z.2

structure Names (d : X → Slots T) (t : S → T) where
  number : Pins d ≃ S
  tag : ∀ z, t (number z) = colors d z

def loadBy [Fintype X] (d : X → Slots T) := count (colors d)

variable {a : X → A} {a' : Z → A} {t : S → T} {u : R → T}

namespace Names

theorem count_eq [Fintype X] [Fintype S] {d : X → Slots T} (v : Names d t) :
    count t = loadBy d := funext (count_of_eq (e := v.number) v.tag)

theorem sizes [Fintype X] [Fintype S] {d : X → Slots T} (v : Names d t) :
    Fintype.card S = ∑ x, (d x).degree := by
  rw [← Fintype.card_congr v.number]
  simp [Pins,Fintype.card_sigma]

def owner {d : X → Slots T} (v : Names d t) (s : S) := (v.number.symm s).1

@[simp] theorem owns {d : X → Slots T} (v : Names d t) (z : Pins d) :
    v.owner (v.number z) = z.1 := by simp [owner]

end Names

def onPins {d : I → Slots T} {e : X → Slots T} (v : I ↪ X) (h : ∀ i, e (v i) = d i) :
    Pins d ↪ Pins e where
  toFun z := ⟨v z.1,Fin.cast (congrArg Slots.degree (h z.1)).symm z.2⟩
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    obtain rfl : x = y := v.injective (congrArg Sigma.fst he)
    have hm : i.val = j.val := congrArg (fun z : Pins e => z.2.val) he
    rw [Fin.ext hm]

theorem onPins_tag {d : I → Slots T} {e : X → Slots T} (v : I ↪ X)
    (h : ∀ i, e (v i) = d i) (z : Pins d) :
    colors e (onPins v h z) = colors d z := by
  have he {f g : Slots T} (hg : g = f) (j : Fin f.degree) :
      g.tag (Fin.cast (congrArg Slots.degree hg).symm j) = f.tag j := by cases hg;rfl
  exact he (h z.1) z.2

theorem ports [Fintype I] [Fintype S] [Fintype R] (d : A → Slots T) (v : Match a a' I)
    (p : Names (d ∘ a) t) (q : Names (d ∘ a') u)
    (h : ∀ l, count t l ≤ count u l) :
    ∃ f : Includes t u, ∀ i j k, (k : Fin (d (a' (v.right i))).degree).val = (j : Fin (d (a (v.left i))).degree).val →
      f.use (p.number ⟨v.left i,j⟩) = q.number ⟨v.right i,k⟩ := by
  let c := d ∘ a ∘ v.left
  have he (i) : (d ∘ a') (v.right i) = c i := congrArg d (v.eq i).symm
  let l := onPins (d := c) (e := d ∘ a) v.left (fun _ => rfl)
  let r := onPins v.right he
  have hh (z : Pins c) : u (q.number (r z)) = t (p.number (l z)) := by
    rw [p.tag,q.tag,onPins_tag v.right he]
    rfl
  obtain ⟨f,hf⟩ := includes_extension h (p.number.injective.comp l.injective)
    (q.number.injective.comp r.injective) hh
  refine ⟨f,fun i j k hk => (hf ⟨i,j⟩).trans (congrArg q.number ?_)⟩
  exact congrArg (fun s => (⟨v.right i,s⟩ : Pins (d ∘ a')))
    (Fin.ext (show (r ⟨i,j⟩).2.val = k.val from hk.symm))

end
end Profiles

