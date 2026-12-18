module
public import Bethe.IndexedMessages

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Law
variable (L : Law c W) {X : Assign c W} {x : L.tree.V → ℝ} {t : ℝ}

theorem tilt_total (ht : 0 ≤ t) (v : L.tree.V) :
    (L.tree.field t ht).total c (L.tree.field t ht).b (L.tree.msg c x) v =
    L.tree.total c L.tree.b (L.tree.msg c x) v + t :=
  add_right_comm _ _ _

theorem assigned_shift (hc : 0 < c) (ht : 0 ≤ t)
    (hx : ∀ a z i, x (a.seen z i) = X.val a i)
    (hs : (L.tree.field t ht).BP c x (L.tree.msg c x)) : (X.applyLaw hc L).BPAt t := by
  refine (ae_map_iff (X.mdecorate hc).aemeasurable msolutionAt).mpr ?_
  filter_upwards [L.reach_ae (hs.root.and (hs.nonneg.and hs.solved.balance))] with r hr
  obtain ⟨z,hz⟩ := hr
  intro i hi
  obtain ⟨h1,h2,h3⟩ := hz i hi
  apply obeyAt_iff.mpr
  erw [L.tilt_total ht,L.total_read hx,hx] at h1
  refine ⟨h1,fun j hj => ?_⟩
  change j ∈ r.1.near i at hj
  have ha := h2 _ (port z hj)
  have hb := h3 _ (port z hj)
  erw [L.msg_read hx z hj] at ha
  change L.tree.msg c x _ _ + L.tree.receive c (L.tree.msg c x) _ _ =
    (L.tree.field t ht).total c (L.tree.field t ht).b (L.tree.msg c x) _ at hb
  erw [L.tilt_total ht,L.msg_read hx z hj,L.receive_read hx z hj,L.total_read hx] at hb
  exact ⟨ha,hb⟩

/-- Attainment by a measurable assignment including the messages, at
each nonnegative additional field. -/
theorem attained_shift (hc : 0 < c) (ht : 0 ≤ t) : ∃ X : Assign c W,
    L.Same (X.applyLaw hc L) ∧ (X.applyLaw hc L).BPAt t ∧
    (X.applyLaw hc L).tilted t = (L.curve t : EReal) := by
  obtain ⟨F,hF⟩ := Tree.deterministic_extended hc (L.tree.field_bounded L.bounded ht)
  let H := fun n => (F n).shift ht
  obtain ⟨_,hb,he,_⟩ := hF _ (.refl _) (L.tree.field_bounded L.bounded ht)
  refine ⟨L.choose H,(L.choose H).same hc L,L.assigned_shift hc ht (L.chosen H) hb,?_⟩
  rw [L.tilted_change hc ht _ (Tree.Rule.trial_limit H L.tree) (L.chosen H),
    L.curve_eq hc,Tree.curve_field _ _ ht]
  exact he

theorem maxima_shift (hc : 0 < c) (ht : 0 ≤ t) :
    IsGreatest (L.scores t) (L.curve t : EReal) ∧
    IsGreatest {z | ∃ M : Law c W, L.Same M ∧ M.BPAt t ∧ z = M.tilted t} (L.curve t : EReal) := by
  obtain ⟨X,hx,hb,he⟩ := L.attained_shift hc ht
  have hh : IsGreatest (L.scores t) (L.curve t : EReal) := by
    rw [L.curve_eq hc];exact L.positive_maximum hc ht
  refine ⟨hh,⟨_,hx,hb,he.symm⟩,?_⟩
  rintro z ⟨M,hm,_,rfl⟩
  exact hh.2 ⟨M,hm,rfl⟩

end Law
end
end Bethe.Net
