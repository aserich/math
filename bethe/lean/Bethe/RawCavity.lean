module
public import Bethe.RawBP

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Law
variable (L : Law c W) {X : Assign c W} {x : L.tree.V → ℝ}
  (hx : ∀ a z i, x (a.seen z i) = X.val a i)
include hx

theorem msg_read (z : Hue) (hj : j ∈ a.near i) :
    L.tree.msg c x (a.seen z i) (a.rank z i j) = (X.put a).u i j := by
  change logOdds c (send c (a.weight z i (a.rank z i j)) (x (a.seen z i))
    (x ((a.seen z i).shift (a.rank z i j)))) = _
  erw [weight_rank z hj,State.step_to z hj,hx,hx]
  rfl

theorem receive_read (z : Hue) (hj : j ∈ a.near i) :
    L.tree.receive c (L.tree.msg c x) (a.seen z i) (a.rank z i j) = (X.put a).receive i j := by
  change g c (a.weight z i (a.rank z i j))
    (L.tree.msg c x ((a.seen z i).shift (a.rank z i j)) (a.back z i (a.rank z i j))) = _
  erw [weight_rank z hj,State.step_to z hj,back_rank z hj,L.msg_read hx z (a.sym i j hj)]
  rfl

theorem total_read (a : Net c W) (z : Hue) (i : ℕ) :
    L.tree.total c L.tree.b (L.tree.msg c x) (a.seen z i) = (X.put a).total i := by
  change a.b i + (∑ p ∈ (a.near i).image (a.rank z i),
    L.tree.receive c (L.tree.msg c x) (a.seen z i) p) =
    a.b i + ∑ j ∈ a.near i, (X.put a).receive i j
  rw [sum_image (a.rank_inj z i)]
  exact congrArg (a.b i + ·) (sum_congr rfl fun j hj => L.receive_read hx z hj)

theorem assigned_bp (hc : 0 < c) (hs : L.tree.BP c x (L.tree.msg c x)) :
    (X.applyLaw hc L).BP := by
  refine (ae_map_iff (X.mdecorate hc).aemeasurable msolution).mpr ?_
  filter_upwards [L.reach_ae (hs.root.and (hs.nonneg.and hs.solved.balance))] with r hr
  obtain ⟨z,hz⟩ := hr
  intro i hi
  obtain ⟨h1,h2,h3⟩ := hz i hi
  apply obey_iff.mpr
  erw [L.total_read hx,hx] at h1
  refine ⟨h1,fun j hj => ?_⟩
  change j ∈ r.1.near i at hj
  have ha := h2 _ (port z hj)
  have hb := h3 _ (port z hj)
  erw [L.msg_read hx z hj] at ha
  erw [L.msg_read hx z hj,L.receive_read hx z hj,L.total_read hx] at hb
  exact ⟨ha,hb⟩

end Law
end
end Bethe.Net
