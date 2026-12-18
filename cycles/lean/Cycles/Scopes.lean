module
public import Cycles.Network

@[expose] public section
namespace Cycles.Network
noncomputable section
open Finset
open scoped Classical

variable {C : Type} {G H : Network C} {r n : ℕ} {x : G.Node} {y : H.Node}
    {R : G.Node → H.Node → Prop} {i : G.V} {j : H.V} {a : G.A} {b : H.A}

theorem in_scope : i ∈ G.scope a ↔ a ∈ G.incident i := mem_scope.trans mem_incident.symm

theorem inc_near (h : a ∈ G.incident i) : Near G.adj (G.var i) 1 (G.fac a) :=
  Near.one (adj_iff.mpr (in_scope.mpr h))

theorem scope_near (h : i ∈ G.scope a) : Near G.adj (G.fac a) 1 (G.var i) :=
  (inc_near (in_scope.mp h)).symm G.adj_symm

theorem Iso.inc (h : G.Iso H r (G.var i) (H.var j) R) (hr : 1 ≤ r) :
    Match (G.incident i) (H.incident j) (fun a b => R (G.fac a) (H.fac b) ∧ a ∈ G.incident i) :=
  h.facts.restrict
    (fun _ ha => mem_factors.mpr ((inc_near ha).mono hr))
    (fun _ ha => mem_factors.mpr ((inc_near ha).mono hr))
    (fun e => in_scope.symm.trans ((h.incidences h.base.root e).trans in_scope))

theorem Iso.scopes (h : G.Iso H r (G.var i) (H.var j) R) (hr : 2 ≤ r)
    (ha : R (G.fac a) (H.fac b)) (hi : a ∈ G.incident i) :
    Match (G.scope a) (H.scope b) (fun k l => R (G.var k) (H.var l) ∧ k ∈ G.scope a) := by
  have hj : b ∈ H.incident j :=
    in_scope.mp ((h.incidences h.base.root ha).mp (in_scope.mpr hi))
  exact h.vars.restrict
    (fun _ h' => mem_ball.mpr (((inc_near hi).trans (scope_near h')).mono hr))
    (fun _ h' => mem_ball.mpr (((inc_near hj).trans (scope_near h')).mono hr))
    (fun e => h.incidences e ha)

theorem degree_V (i : G.V) :
    (univ.filter (G.adj (G.var i))).card ≤ (G.incident i).card := by
  refine (card_le_card (t := (G.incident i).image G.fac) ?_).trans card_image_le
  rintro (j|a) h
  · have he := (mem_filter.mp h).2
    simp [adj,arc,var] at he
  · exact mem_image.mpr ⟨a,in_scope.mp (adj_iff.mp (mem_filter.mp h).2),rfl⟩

theorem degree_A (a : G.A) :
    (univ.filter (G.adj (G.fac a))).card ≤ (G.scope a).card := by
  refine (card_le_card (t := (G.scope a).image G.var) ?_).trans card_image_le
  rintro (i|b) h
  · exact mem_image.mpr ⟨i,adj_iff.mp (G.adj_symm _ _ (mem_filter.mp h).2),rfl⟩
  · have he := (mem_filter.mp h).2
    simp [adj,arc,fac] at he

theorem sum_shares (G : Network C) (f : G.A → ℝ) (hp : ∀ a, 0 < (G.scope a).card) :
    (∑ i, ∑ a ∈ G.incident i, f a / (G.scope a).card) = ∑ a, f a := by
  simp only [incident, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have h : (0:ℝ) < (G.scope a).card := by exact_mod_cast hp a
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ h.ne'

theorem count_factors (G : Network C) {d : ℕ} (hd : ∀ i, (G.incident i).card ≤ d)
    (hp : ∀ a, 0 < (G.scope a).card) : Fintype.card G.A ≤ Fintype.card G.V * d := by
  calc
    _ = (univ.biUnion G.incident).card := by
      have he : univ.biUnion G.incident = univ := by
        ext a
        obtain ⟨i,hi⟩ := card_pos.mp (hp a)
        exact iff_of_true (mem_biUnion.mpr ⟨i,mem_univ _,in_scope.mp hi⟩) (mem_univ _)
      rw [he,card_univ]
    _ ≤ _ := by simpa only [card_univ] using
        card_biUnion_le_card_mul univ G.incident d (fun i _ => hd i)

end
end Cycles.Network
