module
public import Bethe.RawCavity
public import Bethe.WeakLocalLimits
public import Bethe.WeakLaw

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Law
variable (L : Law c W)

theorem weak_equiv (M : Law c W) : L.Same M ↔ L.tree.Weak (fun _ => M.tree) :=
  (L.same_iff M).trans (Tree.same_iff_weak L.bounded M.bounded)

theorem one_copy (a : Net c W) (z : Hue) (i : ℕ) :
    ∃ e : L.tree.Vertex (a.seen z i) ≃ {j // a.Reach i j}, ∀ v,
    L.tree.arrival (a.seen z i) v.val = a.seen z (e v).val :=
  ⟨L.component a z i,fun v => L.arrival a z i v.val⟩

def decorations := {r : EReal | ∃ M : Law c W, L.Same M ∧ r = M.objective}
def fixed := {r : EReal | ∃ M : Law c W, L.Same M ∧ M.BP ∧ r = M.objective}
def bethe : EReal := sSup L.decorations

theorem attained (hc : 0 < c) : ∃ X : Assign c W, L.Same (X.applyLaw hc L) ∧
    (X.applyLaw hc L).BP ∧ (X.applyLaw hc L).objective = (L.tree.bethe c : EReal) := by
  obtain ⟨F,hF⟩ := Tree.deterministic_extended hc L.bounded
  obtain ⟨ht,hb,he,_⟩ := hF L.tree (.refl _) L.bounded
  exact ⟨L.choose F,(L.choose F).same hc L,L.assigned_bp (L.chosen F) hc hb,
    (L.change_objective hc _ ht (L.chosen F)).trans he⟩

/-- On laws of ordinary rooted marked trees, with no port balance
hypothesis. The second maximum requires all the cavity equations on
the entire sampled component. -/
theorem maxima (hc : 0 < c) :
    IsGreatest L.decorations (L.tree.bethe c : EReal) ∧
    IsGreatest L.fixed (L.tree.bethe c : EReal) := by
  obtain ⟨X,hx,hb,he⟩ := L.attained hc
  have hh : (L.tree.bethe c : EReal) ∈ upperBounds L.decorations := by
    rintro r ⟨M,hm,rfl⟩
    rw [← M.objective_eq hc,((L.same_iff M).mp hm).bethe c]
    exact M.shade.extended_le hc M.bounded
  refine ⟨⟨⟨_,hx,he.symm⟩,hh⟩,⟨⟨_,hx,hb,he.symm⟩,?_⟩⟩
  rintro r ⟨M,h,_,hr⟩
  exact hh ⟨M,h,hr⟩

theorem bethe_eq (hc : 0 < c) : L.bethe = (L.tree.bethe c : EReal) :=
  (L.maxima hc).1.csSup_eq

theorem order_identity (hc : 0 < c) : sSup (L.tree.allRules c) = L.bethe :=
  (Tree.extended_tree_identity hc L.bounded).trans (L.bethe_eq hc).symm

theorem local_limits {G : ℕ → Graph} {M : ∀ n, Model (G n)}
    (h : WeakLocal M L.tree) (hc : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W) :
    ∃ B : ℝ, Tendsto (fun n => (M n).pressure) atTop (𝓝 B) ∧
      Tendsto (fun n => (M n).bethe) atTop (𝓝 B) ∧
      IsGreatest L.decorations (B : EReal) ∧ IsGreatest L.fixed (B : EReal) := by
  have hs := h.sequence hc hb L.bounded
  exact ⟨_,hs.limits.1,hs.limits.2,L.maxima hs.positive⟩

end Law
end
end Bethe.Net
