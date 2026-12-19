module
public import OddSpin.Padding

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The finite tower predictions commute with grid refinement -/
open Set Moment OneStep
variable {ms ns : List ℝ} {a b c δ : ℝ} {i : ℕ} {x y : Box forest}

def Pad.refine (e : Pad ms ns) (x : Mark ms) : Mark ns := (e.keep 0).down x

lemma Pad.same (e : Pad ms ns) (ho : ordered ns) (x : Mark ms) :
    Same (vec (e.refine x)) (vec x) := by
  refine raw_same (vec_cube _) (vec_cube _) fun i => ?_
  filter_upwards [valid_ae (degree i)] with T h
  simp only [vec,coord_raw _ _ i h]
  exact (e.keep 0).check h x (levels_of_ordered ho) (range_small _) _

lemma Pad.keep_packet (e : Pad ms ns) (ha : Tiny a) (x : Mark ms) :
    packet ha (e.refine x) = (e.keep 0).weights (packet ha x) := by
  rw [weights]
  refine Law.eq ?_ ?_ ?_
  · exact Law.canon_bind₂ ..
  · exact Law.canon_map ..
  intro f
  rw [Law.map_avg,packet_avg,packet_avg]
  simp only [plus,minus,refine,Pad.tags]
  simp only [weights,Law.map_avg]

lemma Pad.loads (e : Pad ms ns) (ha : Tiny a) (x : Mark ms) (n : ℕ) :
    copiesOf ha (e.refine x) n = (e.keep 0).weights (copiesOf ha x n) := by
  simp only [copiesOf,e.keep_packet,(e.keep 0).copies]

lemma Pad.same_value (e : Pad ms ns) (c : ℝ) (ha : Tiny a) (x : Mark ms) :
    value c ha (e.refine x) = value c ha x := by
  unfold value
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [e.loads,revenue,weights,Law.map_avg]
  simp only [e.cost,revenue]

lemma Pad.same_reply (e : Pad ms ns) (ho : ordered ns) (c : ℝ)
    (ha : Tiny a) (x : Mark ms) :
    Same (reply c ha (e.refine x)) (reply c ha x) := by
  refine raw_same (reply_cube ..) (reply_cube ..) fun i => ?_
  filter_upwards [valid_ae (degree i)] with T h
  rw [raw_return _ _ _ _ h,raw_return _ _ _ _ h]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [e.loads,posterior,(e.keep 0).renew]
  exact (e.keep 0).check h _ (levels_of_ordered ho) (range_small _) _

lemma closeAt.congr {z w : Box forest} (h : closeAt x y i δ) (ha : Same z x)
    (hb : Same w y) : closeAt z w i δ := by
  filter_upwards [h,ha i,hb i] with t h₀ h₁ h₂
  rwa [h₁,h₂]

theorem any_uniform (ho : ordered ms) (hp : ordered ns) (hc : 0≤c)
    (ha : Tiny a) (hb : Tiny b) (z : Mark ms) (w : Mark ns)
    (hδ : 0 ≤ δ) (h : closeAt (vec z) (vec w) 0 δ) (i : ℕ) :
    closeAt (reply c ha z) (reply c hb w) i (allowance c a b δ i) := by
  obtain ⟨ls,hl,_,⟨e⟩,⟨f⟩⟩ := merge_grids ho hp
  have hh := finite_uniform hl hc hb ha (f.refine w) (e.refine z) hδ
    (h.congr (e.same hl _) (f.same hl _)) i
  exact hh.congr (fun j => (e.same_reply hl _ _ _ j).symm)
    (fun j => (f.same_reply hl _ _ _ j).symm)


end
end OddSpin.Layer
