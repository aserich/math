module
public import Cycles.Transport
public import Cycles.Lift

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Finset Labels
open scoped Classical

variable {C X : Type} [Fintype X]

/-- A single measurable order rule on marked incidence balls of a given
radius. Its output is specified on finite representatives of the balls. -/
structure Rule (C X : Type) [Fintype X] (s : ℕ) where
  use : ∀ G : Network C, Policy G.V X
  same : ∀ {G H : Network C} {i j R}, G.Iso H s (G.var i) (H.var j) R →
    ∀ w : Sample G.V, ∀ z : Sample H.V,
    (∀ ⦃a b⦄, R (G.var a) (H.var b) → z.1 b = w.1 a) →
    (∀ ⦃a b⦄, R (G.var a) (H.var b) → w.1 a < w.1 i → z.2 b = w.2 a) →
    (use G).p w i = (use H).p z j

namespace Rule
variable {s r : ℕ} {G H : Network C} {i : G.V} {j : H.V}

theorem local_use (P : Rule C X s) (G : Network C) : (P.use G).Local G.frame s := by
  rintro i j e ⟨R,h,he⟩ w z ht hu
  apply P.same h
  · exact fun _ _ ha => he ha ▸ ht _ (h.vars.src ha)
  · exact fun _ _ ha hlt => he ha ▸ hu _ (h.vars.src ha) hlt

def enlarge (P : Rule C X s) (h : s ≤ r) : Rule C X r where
  use := P.use
  same e w z ht hu := by
    apply P.same (e.sub e.base.root (.self 0) ((Nat.zero_add _).trans_le h))
    · exact fun _ _ ha => ht ha.1
    · exact fun _ _ ha => hu ha.1

variable {u : G.Node} {v : H.Node} {R : G.Node → H.Node → Prop}

theorem nearby (P : Rule C X s) (h : G.Iso H r u v R) {l : ℕ} (hl : l+s ≤ r)
    (hi : Near G.adj u l (G.var i)) (he : R (G.var i) (H.var j))
    {w : Sample G.V} {z : Sample H.V} (hw : Agree (fun a b => R (G.var a) (H.var b)) w z) :
    (P.use G).p w i = (P.use H).p z j :=
  P.same (h.sub he hi hl) w z (fun _ _ ha => (hw ha.1).1) (fun _ _ ha _ => (hw ha.1).2)

theorem outputs [LinearOrder X] [OrderBot X]
    (P : Rule C X s) (h : G.Iso H r u v R) {l : ℕ} (hl : l+s ≤ r)
    (hi : Near G.adj u l (G.var i)) (he : R (G.var i) (H.var j))
    {w : Sample G.V} {z : Sample H.V} (hw : Agree (fun a b => R (G.var a) (H.var b)) w z) :
    (P.use G).output w i = (P.use H).output z j := by
  rw [Policy.output,Policy.output,P.nearby h hl hi he hw,(hw he).2]

structure Copy (G H : Network C) (s : ℕ) (j : H.V) where
  root : G.V
  rel : G.Node → H.Node → Prop
  iso : G.Iso H s (G.var root) (H.var j) rel

def found (G H : Network C) (s : ℕ) (j : H.V) := Nonempty (Copy G H s j)

variable (P : Policy G.V X) [Nonempty X]

def transfer (s : ℕ) (H : Network C) : Policy H.V X where
  p z j :=
    if h : found G H s j then
      let a := Classical.choice h
      P.p (a.iso.vars.back z) a.root
    else Dist.uniform X
  meas j x := by
    by_cases h : found G H s j
    · simp only [dite_eq_left h]
      exact (P.meas _ _).comp (Classical.choice h).iso.vars.back_meas
    · simp only [dite_eq_right h]
      exact measurable_const
  earlier j t u v h := by
    by_cases hj : found G H s j
    · simp only [dite_eq_left hj]
      let a := Classical.choice hj
      exact P.earlier a.root _ _ _ (a.iso.vars.pull_ext a.iso.base.root h)
    · simp only [dite_eq_right hj]

theorem agrees (hP : P.Local G.frame s)
    (h : G.Iso H s (G.var i) (H.var j) R) (w : Sample G.V) (z : Sample H.V)
    (ht : ∀ ⦃a b⦄, R (G.var a) (H.var b) → z.1 b = w.1 a)
    (hu : ∀ ⦃a b⦄, R (G.var a) (H.var b) → w.1 a < w.1 i → z.2 b = w.2 a) :
    P.p w i = (transfer P s H).p z j := by
  have hj : found G H s j := ⟨⟨i,R,h⟩⟩
  let b := Classical.choice hj
  simp only [transfer,dite_eq_left hj]
  obtain ⟨e,he,he'⟩ := Network.acts_of_iso (h.trans b.iso.symm)
  apply hP he
  · intro a ha
    obtain ⟨c,hc⟩ := h.v_fwd ha
    obtain ⟨d,hd⟩ := b.iso.symm.v_fwd (h.vars.tgt hc)
    rw [he' (show Match.thenR R (flip b.rel) (G.var a) (G.var d) from ⟨_,hc,hd⟩)]
    exact (b.iso.vars.pull_at z.1 hd).trans (ht hc)
  · intro a ha hlt
    obtain ⟨c,hc⟩ := h.v_fwd ha
    obtain ⟨d,hd⟩ := b.iso.symm.v_fwd (h.vars.tgt hc)
    rw [he' (show Match.thenR R (flip b.rel) (G.var a) (G.var d) from ⟨_,hc,hd⟩)]
    exact (b.iso.vars.pull_at z.2 hd).trans (hu hc hlt)

def extend (hP : P.Local G.frame s) : Rule C X s where
  use := transfer P s
  same := by
    intro H J i j R h w z ht hu
    by_cases hi : found G H s i
    · let a := Classical.choice hi
      let v := a.iso.vars.back w
      have hw := a.iso.vars.back_agree w
      rw [← agrees P hP a.iso v w (fun _ _ k => (hw k).1) (fun _ _ k _ => (hw k).2)]
      apply agrees P hP (a.iso.trans h)
      · rintro k l ⟨m,hm,hm'⟩
        cases m with
        | inl m => exact (ht hm').trans (hw hm).1
        | inr m => have e := a.iso.kind hm; simp [Network.color,Network.var] at e
      · rintro k l ⟨m,hm,hm'⟩ hlt
        cases m with
        | inl m =>
          have hl : w.1 m < w.1 i := by rw [(hw hm).1,(hw a.iso.base.root).1]; exact hlt
          exact (hu hm' hl).trans (hw hm).2
        | inr m => have e := a.iso.kind hm; simp [Network.color,Network.var] at e
    · have hj : ¬found G J s j := by
        rintro ⟨a⟩
        exact hi ⟨⟨a.root,_,a.iso.trans h.symm⟩⟩
      simp only [transfer,dite_eq_right hi,dite_eq_right hj]

theorem extend_same (hP : P.Local G.frame s) (w : Sample G.V) (i : G.V) :
    ((extend P hP).use G).p w i = P.p w i := by
  refine (agrees P hP (Network.Iso.refl G s (G.var i)) w w ?_ ?_).symm
  · exact fun _ _ h => congrArg _ (Sum.inl.inj h.2).symm
  · exact fun _ _ h _ => congrArg _ (Sum.inl.inj h.2).symm

theorem extend_value [LinearOrder X] [OrderBot X] (hP : P.Local G.frame s)
    (K : (G.V → X) → ℝ) : ((extend P hP).use G).value K = P.value K := by
  unfold Policy.value
  apply integral_congr_ae
  filter_upwards with w
  have he : ((extend P hP).use G).output w = P.output w := by
    funext i; rw [Policy.output,Policy.output,extend_same]
  simp only [Policy.payoff,he,extend_same]

end Rule
end
end Cycles
