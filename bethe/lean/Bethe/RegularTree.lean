module
public import Bethe.RegularBethe
public import Bethe.InfiniteBP

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


variable {n : ℕ}

def tree (n : ℕ) (hw : 0 ≤ w) : Tree where
  V := Unit
  μ := Measure.dirac ()
  ports _ := range n
  move v _ := v
  back _ i := i
  b _ := 0
  w _ _ := w
  mp := measurable_const
  mm _ := measurable_id
  mr _ := measurable_const
  mb := measurable_const
  mw _ := measurable_const
  hb _ := le_rfl
  hw _ _ := hw
  incidence _ _ h := h
  reverse _ _ _ := rfl
  twice _ _ _ := rfl
  same _ _ _ := rfl
  balance _ _ := rfl

theorem bounded (n : ℕ) (hw : 0 ≤ w) : (tree n hw).Bounded w :=
  ⟨hw,fun _ => hw,fun _ _ => le_rfl⟩

theorem finite (n : ℕ) (hw : 0 ≤ w) : (tree n hw).FiniteMean := by
  apply Tree.Cap.finite (d:=n)
  intro v;exact (card_range n).le

theorem eval (n : ℕ) (hw : 0 ≤ w) (c : ℝ) (x : (tree n hw).V → ℝ) :
    (tree n hw).value c x = score n c w (x ()) := by
  have he : (tree n hw).utility c x = fun _ => score n c w (x ()) := by
    funext v
    have hu : v = () := Subsingleton.elim (α:=Unit) _ _
    rw [hu]
    simp [Tree.utility,Tree.vertex,Tree.star,Tree.edge,tree,score]
    ring
  rw [Tree.value,he,integral_const,probReal_univ,one_smul]

theorem score_bound (hc : 0 < c) (hw : 0 ≤ w) (n : ℕ) {x : ℝ} (hx : Allowed c x) :
    score n c w x ≤ (tree n hw).bethe c := by
  have he : (tree n hw).Trial c (fun _ => x) := ⟨measurable_const,fun _ => hx⟩
  rw [← eval n hw c (fun _ => x),Tree.bethe_eq hc (bounded n hw),
    Tree.optimum_best hc (bounded n hw) (finite n hw)]
  exact he.le hc (bounded n hw) (finite n hw)

theorem constant_msg (hn : 2 ≤ n) (hw : 0 ≤ w) {x : (tree n hw).V → ℝ}
    (h : (tree n hw).BP c x ((tree n hw).msg c x)) :
    ∃ u, 0 ≤ u ∧ u = (n-1 : ℝ)*g c w u ∧ x () = spin c (n * g c w u) := by
  obtain ⟨v,hv,he,hx⟩ := (h.nonneg.and (h.solved.eqn.and h.root)).exists
  have hp : 0 ∈ (tree n hw).ports v := mem_range.mpr (by omega)
  let u := (tree n hw).msg c x v 0
  refine ⟨u,hv _ hp,?_,?_⟩
  · have hh := he _ hp
    change u = 0 + ∑ _ ∈ (range n).erase 0, g c w u at hh
    simpa [sum_const,card_erase_of_mem (show 0 ∈ range n from hp),Nat.cast_sub
      (show 1 ≤ n by omega)] using hh
  change x v = spin c (0 + ∑ _ ∈ range n, g c w u) at hx
  have hu : v = () := Subsingleton.elim (α:=Unit) _ _
  simpa [hu] using hx

theorem opt_trial (hn : 2 ≤ n) (hc : 0 < c) (hw : 0 ≤ w) :
    ∃ v, 0 ≤ v ∧ defect n c w v = 0 ∧
      (tree n hw).bethe c = score n c w (spin c (n*v)) := by
  obtain ⟨x,hx⟩ := Tree.greatest_exists hc (bounded n hw)
  obtain ⟨u,hu,he,hg⟩ := constant_msg hn hw (hx.bp hc (bounded n hw))
  refine ⟨g c w u,g_nn hc hw hu, (defect_iff hc hw _ _).mpr (by rw [← he]),?_⟩
  rw [Tree.bethe_eq hc (bounded n hw),← hx.1.value hc (bounded n hw) (finite n hw),
    eval,hg]

end
end Bethe.Regular
