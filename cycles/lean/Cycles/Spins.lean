module
public import Cycles.Scopes
public import Cycles.Witness

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

/-- Ordered alphabet, including the one-state case. -/
abbrev Spin (b : ℕ) := Fin (b+1)

/-- A positive-arity factor marked by its table of log weights. -/
structure Interaction (b : ℕ) where
  arity : ℕ
  pos : 0 < arity
  φ : (Fin arity → Spin b) → ℝ

variable {b : ℕ}

def Interaction.eval (a : Interaction b) (x : ℕ → Spin b) := a.φ (fun k => x k.val)

/-- Factor graph with ordered slots. -/
structure System (b : ℕ) where
  V : Type
  A : Type
  [fv : Fintype V]
  [fa : Fintype A]
  [nv : Nonempty V]
  mark : A → Interaction b
  slot : ∀ a, Fin (mark a).arity → V

attribute [instance] System.fv System.fa System.nv

namespace System
variable (G : System b)

abbrev n : ℝ := Fintype.card G.V
theorem n_pos : 0 < G.n := by exact_mod_cast (Fintype.card_pos (α := G.V))

abbrev net : Network (Interaction b) where
  V := G.V
  A := G.A
  mark := G.mark
  atPort a p i := ∃ h : p < (G.mark a).arity, G.slot a ⟨p,h⟩ = i

structure Admissible (d : ℕ) (D : ℝ) : Prop where
  degree : ∀ i, (G.net.incident i).card ≤ d
  arity : ∀ a, (G.mark a).arity ≤ d
  bound : ∀ a x, |(G.mark a).φ x| ≤ D
  super : ∀ a, Attractive (G.mark a).φ

def term (y : G.V → Spin b) (a : G.A) := (G.mark a).φ (y ∘ G.slot a)
def energy (y : G.V → Spin b) := ∑ a, G.term y a
def P := log (partition G.energy) / G.n

theorem scope_iff {i : G.V} {a : G.A} :
    i ∈ G.net.scope a ↔ ∃ k, G.slot a k = i := by
  rw [Network.mem_scope]
  exact ⟨fun ⟨p,h,e⟩ => ⟨⟨p,h⟩,e⟩,fun ⟨k,h⟩ => ⟨k.val,k.isLt,h⟩⟩

theorem slot_mem (a : G.A) (k : Fin (G.mark a).arity) :
    G.slot a k ∈ G.net.scope a := (G.scope_iff).mpr ⟨k,rfl⟩

theorem scope_size (a : G.A) : (G.net.scope a).card ≤ (G.mark a).arity := by
  have he : G.net.scope a = univ.image (G.slot a) := by ext; simp [G.scope_iff]
  rw [he]
  exact card_image_le.trans (by simp)

theorem scope_pos (a : G.A) : 0 < (G.net.scope a).card :=
  card_pos.mpr ⟨_,G.slot_mem a ⟨0,(G.mark a).pos⟩⟩

def read (y : G.V → Spin b) (a : G.A) (p : ℕ) :=
  if h : p < (G.mark a).arity then y (G.slot a ⟨p,h⟩) else 0

theorem term_eq (y : G.V → Spin b) (a : G.A) :
    G.term y a = (G.mark a).eval (G.read y a) := by
  unfold term Interaction.eval
  congr 1
  funext k
  simp [read]

variable {G} {H : System b} {i : G.V} {j : H.V} {r : ℕ}
  {R : G.net.Node → H.net.Node → Prop} {d : ℕ} {D : ℝ}

theorem term_match (h : G.net.Iso H.net r (G.net.var i) (H.net.var j) R)
    (hr : 2 ≤ r) {a : G.A} {a' : H.A} (ha : R (G.net.fac a) (H.net.fac a'))
    (hi : a ∈ G.net.incident i) {y : G.V → Spin b} {z : H.V → Spin b}
    (hy : ∀ ⦃u v⦄, R (G.net.var u) (H.net.var v) → u ∈ G.net.scope a → y u = z v) :
    G.term y a = H.term z a' := by
  have hm : G.mark a = H.mark a' := h.marks ha
  rw [term_eq,term_eq,hm]
  apply congrArg (H.mark a').eval
  funext p
  by_cases hp : p < (G.mark a).arity
  · let k : Fin (G.mark a).arity := ⟨p,hp⟩
    have hs := G.slot_mem a k
    obtain ⟨v,hv,_⟩ := (h.scopes hr ha hi).fwd _ hs
    have hx : G.net.atPort a p (G.slot a k) := ⟨hp,rfl⟩
    obtain ⟨hp',he⟩ := (h.at_iff hv ha p).mp hx
    rw [read,read,dite_eq_left hp,dite_eq_left hp',he]
    exact hy hv hs
  · have hp' : ¬ p < (H.mark a').arity := by rwa [← hm]
    simp only [read,dite_eq_right hp,dite_eq_right hp']

theorem Admissible.attractive (h : G.Admissible d D) : Attractive G.energy := by
  intro y z
  simp only [energy,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  exact h.super a (y ∘ G.slot a) (z ∘ G.slot a)

theorem local_change {y z : G.V → Spin b} (h : Step i y z) :
    G.energy z - G.energy y =
      ∑ a ∈ G.net.incident i, (G.term z a - G.term y a) := by
  unfold energy
  rw [← sum_sub_distrib]
  symm
  apply sum_subset (subset_univ _)
  intro a _ ha
  have he : z ∘ G.slot a = y ∘ G.slot a := by
    funext k
    exact h _ fun e => ha (Network.in_scope.mp ((G.scope_iff).mpr ⟨k,e⟩))
  simp only [term,he,sub_self]

def cost (d : ℕ) (D : ℝ) := (d:ℝ) * (2*|D|)

theorem Admissible.local_cost (h : G.Admissible d D) :
    LocalCost G.net.frame G.energy 2 (cost d D) := by
  constructor
  · intro i y z hy
    rw [local_change hy]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb (a : G.A) : |G.term z a - G.term y a| ≤ 2*|D| :=
      (abs_sub _ _).trans ((add_le_add (h.bound a _) (h.bound a _)).trans (by linarith [le_abs_self D]))
    refine (sum_le_sum (fun a _ => hb a)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree i) (by positivity)
  · rintro i j e ⟨R,hR,he⟩ y z y' z' hy hz ha hb
    rw [local_change hy,local_change hz]
    refine (hR.inc (by decide)).sum _ _ ?_
    intro a a' h'
    refine congrArg₂ (· - ·) (term_match hR le_rfl h'.1 h'.2 ?_)
      (term_match hR le_rfl h'.1 h'.2 ?_)
    · intro u v he' _
      rw [← he he']
      exact (hb _ (hR.vars.src he')).symm
    · intro u v he' _
      rw [← he he']
      exact (ha _ (hR.vars.src he')).symm

end System
end
end Cycles
