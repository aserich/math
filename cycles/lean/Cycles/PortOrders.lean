module
public import Cycles.FiberSwap

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


variable {b : ℕ} (G : System b)

/-- A separate incidence for each slot, including repeated variables. -/
abbrev Leg := Σ a : G.A, Fin (G.mark a).arity

def legs (i : G.V) : Finset G.Leg := univ.filter (fun t => G.slot t.1 t.2 = i)
@[simp] theorem mem_legs {i : G.V} {t : G.Leg} : t ∈ G.legs i ↔ G.slot t.1 t.2 = i := by
  simp [legs]

abbrev Ordering (i : G.V) := ↥(G.legs i) ≃ Fin (Fintype.card ↥(G.legs i))
instance (i : G.V) : Nonempty (G.Ordering i) := ⟨Fintype.equivFin _⟩
abbrev Orders := ∀ i, G.Ordering i

def portLaw := Dist.uniform G.Orders

/-- All the variable orders are independent and uniform. -/
theorem independent_ports (f : ∀ i, G.Ordering i → ℝ) :
    G.portLaw.E (fun o => ∏ i, f i (o i)) =
      ∏ i, (Dist.uniform (G.Ordering i)).E (f i) := by
  simp only [portLaw,Dist.uniform_E,Orders,Fintype.card_pi, Nat.cast_prod, prod_div_distrib,
    Fintype.prod_sum]

variable {G} {H : System b} {i : G.V} {j : H.V} {R : G.net.Node → H.net.Node → Prop}
  {r : ℕ}

def legRel (R : G.net.Node → H.net.Node → Prop) (i : G.V) (j : H.V)
    (t : G.Leg) (u : H.Leg) :=
  R (G.net.fac t.1) (H.net.fac u.1) ∧ t.2.val = u.2.val ∧ t ∈ G.legs i ∧ u ∈ H.legs j

theorem leg_inc {t : G.Leg} (ht : t ∈ G.legs i) :
    t.1 ∈ G.net.incident i :=
  Network.in_scope.mp (G.scope_iff.mpr ⟨_,G.mem_legs.mp ht⟩)

theorem leg_unique {t : G.Leg} {u u' : H.Leg}
    (h : G.net.Iso H.net r (G.net.var i) (H.net.var j) R)
    (e : legRel R i j t u) (f : legRel R i j t u') : u = u' := by
  have he := h.facts.uniq e.1 f.1
  have he' := e.2.1.symm.trans f.2.1
  cases u with | mk a p =>
    cases u' with | mk a' p' =>
      dsimp only at he he'
      subst a'
      rw [Fin.ext he']

theorem leg_match (h : G.net.Iso H.net r (G.net.var i) (H.net.var j) R) (hr : 1 ≤ r) :
    Match (G.legs i) (H.legs j) (legRel R i j) where
  src e := e.2.2.1
  tgt e := e.2.2.2
  fwd t ht := by
    obtain ⟨a,ha,_⟩ := (h.inc hr).fwd _ (leg_inc ht)
    obtain ⟨hp,he⟩ := (h.at_iff h.base.root ha t.2.val).mp ⟨t.2.isLt,G.mem_legs.mp ht⟩
    exact ⟨⟨a,t.2.val,hp⟩,ha,rfl,ht,H.mem_legs.mpr he⟩
  rev u hu := by
    obtain ⟨a,ha,_⟩ := (h.inc hr).rev _ (leg_inc hu)
    obtain ⟨hp,he⟩ := (h.at_iff h.base.root ha u.2.val).mpr ⟨u.2.isLt,H.mem_legs.mp hu⟩
    exact ⟨⟨a,u.2.val,hp⟩,ha,rfl,G.mem_legs.mpr he,hu⟩
  uniq := leg_unique h
  inj e f := leg_unique h.symm ⟨e.1,e.2.1.symm,e.2.2.2,e.2.2.1⟩
    ⟨f.1,f.2.1.symm,f.2.2.2,f.2.2.1⟩

def sameNumbers (R : G.net.Node → H.net.Node → Prop) (o : G.Orders) (p : H.Orders) :=
  ∀ ⦃i j⦄, R (G.net.var i) (H.net.var j) →
  ∀ (t : ↥(G.legs i)) (u : ↥(H.legs j)), R (G.net.fac t.val.1) (H.net.fac u.val.1) →
    t.val.2.val = u.val.2.val → (o i t).val = (p j u).val

def reindex (m : Match (G.legs i) (H.legs j) (legRel R i j)) : G.Ordering i ≃ H.Ordering j :=
  Equiv.equivCongr m.equiv (finCongr (Fintype.card_congr m.equiv))

theorem reindex_at (m : Match (G.legs i) (H.legs j) (legRel R i j)) (o : G.Ordering i)
    {t : ↥(G.legs i)} {u : ↥(H.legs j)} (h : legRel R i j t u) :
    (o t).val = (reindex m o u).val := by
  have he : m.equiv t = u := Subtype.ext (m.uniq (m.rel_equiv t) h)
  change _ = (o (m.equiv.symm u)).val
  rw [← he,Equiv.symm_apply_apply]

end
end Cycles.System
