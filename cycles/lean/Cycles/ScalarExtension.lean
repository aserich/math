module
public import Cycles.ScalarRule

@[expose] public section
namespace Cycles.OrderRule
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


variable {s : ℕ} (p : OrderRule s)

/-- A finite simple graph realizing the observed incidence ball. -/
structure Realization (H : Network Unit) (s : ℕ) (j : H.V) where
  graph : Graph
  copy : Rule.Copy graph.net H (2*s+1) j

def transfer (H : Network Unit) : Policy H.V Bool where
  p z j :=
    if h : Nonempty (Realization H s j) then
      let a := Classical.choice h
      (p.policy a.graph).p (a.copy.iso.vars.back z) a.copy.root
    else Dist.uniform Bool
  meas j x := by
    by_cases h : Nonempty (Realization H s j)
    · simp only [dite_eq_left h]
      let a := Classical.choice h
      exact ((p.policy a.graph).meas a.copy.root x).comp a.copy.iso.vars.back_meas
    · simp only [dite_eq_right h]
      exact measurable_const
  earlier j t u v h := by
    by_cases hj : Nonempty (Realization H s j)
    · simp only [dite_eq_left hj]
      let a := Classical.choice hj
      exact (p.policy a.graph).earlier a.copy.root _ _ _
        (a.copy.iso.vars.pull_ext a.copy.iso.base.root h)
    · simp only [dite_eq_right hj]

theorem agrees {G : Graph} {H : Network Unit} {i j R}
    (h : G.net.Iso H (2*s+1) (G.edge i) (H.var j) R)
    (w : Sample G.E) (z : Sample H.V)
    (ht : ∀ ⦃a b⦄, R (G.edge a) (H.var b) → z.1 b = w.1 a)
    (hu : ∀ ⦃a b⦄, R (G.edge a) (H.var b) → w.1 a < w.1 i → z.2 b = w.2 a) :
    (p.policy G).p w i = (p.transfer H).p z j := by
  have hj : Nonempty (Realization H s j) := ⟨⟨G,⟨i,R,h⟩⟩⟩
  let a := Classical.choice hj
  simp only [transfer,dite_eq_left hj]
  apply p.policy_same (h.trans a.copy.iso.symm)
  · rintro k l ⟨m,hm,hm'⟩
    cases m with
    | inl m => exact (a.copy.iso.vars.pull_at z.1 hm').trans (ht hm)
    | inr m => have he := h.kind hm; simp [Graph.edge,Network.var,Network.color] at he
  · rintro k l ⟨m,hm,hm'⟩ hlt
    cases m with
    | inl m => exact (a.copy.iso.vars.pull_at z.2 hm').trans (hu hm hlt)
    | inr m => have he := h.kind hm; simp [Graph.edge,Network.var,Network.color] at he

/-- Assign an arbitrary constant on balls that no simple graph realizes. -/
def extend : EdgeRule s where
  use := p.transfer
  same := by
    intro H J i j R h w z ht hu
    by_cases hi : Nonempty (Realization H s i)
    · let a := (Classical.choice hi).copy
      let v := a.iso.vars.back w
      have hw := a.iso.vars.back_agree w
      rw [← p.agrees a.iso v w (fun _ _ k => (hw k).1) (fun _ _ k _ => (hw k).2)]
      apply p.agrees (a.iso.trans h)
      · rintro k l ⟨m,hm,hm'⟩
        cases m with
        | inl m => exact (ht hm').trans (hw hm).1
        | inr m => have he := a.iso.kind hm; simp [Network.color,Network.var] at he
      · rintro k l ⟨m,hm,hm'⟩ hlt
        cases m with
        | inl m =>
          have hl : w.1 m < w.1 i := by rw [(hw hm).1,(hw a.iso.base.root).1]; exact hlt
          exact (hu hm' hl).trans (hw hm).2
        | inr m => have he := a.iso.kind hm; simp [Network.color,Network.var] at he
    · have hj : ¬Nonempty (Realization J s j) := by
        rintro ⟨⟨G,a⟩⟩
        exact hi ⟨⟨G,⟨a.root,_,a.iso.trans h.symm⟩⟩⟩
      simp only [transfer,dite_eq_right hi,dite_eq_right hj]

theorem extend_prob (G : Graph) (z : Sample G.E) (i : G.E) :
    (p.extend.use G.net).prob z i = (p.read G (clamp z) i).val := by
  have ha := p.agrees (G:=G) (Network.Iso.refl G.net (2*s+1) (G.edge i)) z z
    (fun _ _ h => congrArg _ (Sum.inl.inj h.2).symm)
    (fun _ _ h _ => congrArg _ (Sum.inl.inj h.2).symm)
  exact congrArg (fun q : Dist Bool => q true) ha.symm

theorem represents (G : Graph) (z : Uniforms G.E) (i : G.E) :
    (p.extend.use G.net).prob (val z) i = (p.read G z i).val := by
  rw [extend_prob,clamp_val]

theorem restrict_extend : restrict p.extend = p := by
  suffices (restrict p.extend).read = p.read by
    generalize he : restrict p.extend = u at *
    cases p; cases u
    congr
  funext G z i
  exact Subtype.ext (p.represents G z i)

end
end Cycles.OrderRule
