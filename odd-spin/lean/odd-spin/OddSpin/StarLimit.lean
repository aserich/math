module
public import OddSpin.DomainMean

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Extension of the Poisson star to all moments -/
open Moment Set
variable {x y v w : Box forest} {a c d s : ℝ} {ha : Tiny a} {u z : ℕ → Record}

lemma gap_triangle (hx : Cube x) (hy : Cube y) (hz : Cube v) :
    gap x v ≤ gap x y + gap y v := by
  unfold gap
  rw [add_add_add_comm (distAt x y _)]
  refine add_le_add (triangleAt hx hy hz _) ?_
  rw [high,high,high,←(high_sum hx hy).tsum_add (high_sum hy hz)]
  apply (high_sum hx hz).tsum_le_tsum _ ((high_sum hx hy).add (high_sum hy hz))
  intro i
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (triangleAt hx hy hz _) (by positivity)

/-- The site and its gradient are both witnessed by the same finite approximants. -/
structure Graph (c : ℝ) {a : ℝ} (ha : Tiny a) (x : Box forest) (s : ℝ)
    (v : Box forest) : Prop where
  old : x ∈ domain
  new : v ∈ domain
  finite : ∃ u : ℕ → Record, Approaches (fun n => (u n).box) x ∧
    Tendsto (fun n => (u n).site c ha) atTop (𝓝 s) ∧
    Approaches (fun n => (u n).out c ha) v

lemma Record.graph (x : Record) (c : ℝ) {a : ℝ} (ha : Tiny a) :
    Graph c ha x.box (x.site c ha) (x.out c ha) :=
  ⟨x.mem,x.out_mem ..,fun _ => x,constant_approaches _,tendsto_const_nhds,constant_approaches _⟩

lemma scalar_limit (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain)
    (h : Approaches (fun n => (u n).box) x) :
    ∃ s, Tendsto (fun n => (u n).site c ha) atTop (𝓝 s) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have he := (approach_gap (fun n => (u n).cube) hx.1 h).const_mul (c/2)
  rw [mul_zero] at he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  apply (all_value_lip (u N).grid (u n).grid hc ha (u N).mark (u n).mark).trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (gap_triangle (u n).cube hx.1 (u N).cube)
    (by positivity : 0 ≤ c/2))
  rw [gap_comm x,mul_add]
  exact (add_lt_add (hN n hn) (hN N le_rfl)).trans_eq (add_halves _)

theorem graph_exists (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain) :
    ∃ s v, Graph c ha x s v := by
  obtain ⟨u,hu⟩ := hx.2.2
  obtain ⟨s,hs⟩ := scalar_limit hc ha hx hu
  obtain ⟨v,hv,φ,hφ,h⟩ := domain_compact _ (fun n => (u n).out_mem c ha)
  exact ⟨s,v,hx,hv,u ∘ φ,tendsto_at hu hφ.tendsto_atTop,hs.comp hφ.tendsto_atTop,h⟩

lemma Graph.value (h : Graph c ha x s v) (g : Graph c ha y d w) (hc : 0 ≤ c) :
    |s-d| ≤ c/2 * gap x y := by
  obtain ⟨u,hu,he,_⟩ := h.finite
  obtain ⟨z,hz,hg,_⟩ := g.finite
  apply le_of_tendsto_of_tendsto (he.sub hg).abs
    ((gap_cont (fun _ => Record.cube _) (fun _ => Record.cube _) h.old.1 g.old.1 hu hz).const_mul (c/2))
  exact Eventually.of_forall fun n =>
    all_value_lip (z n).grid (u n).grid hc ha _ _

lemma Graph.lip (h : Graph c ha x s v) (g : Graph c ha y d w) (hc : 0 ≤ c) :
    size a (v-w) ≤ c*1024*size a (x-y) := by
  obtain ⟨u,hu,_,he⟩ := h.finite
  obtain ⟨z,hz,_,hg⟩ := g.finite
  apply le_of_tendsto_of_tendsto
    (sub_size_limit ha (fun n => ((u n).out_mem c ha).1) (fun n => ((z n).out_mem c ha).1)
      h.new.1 g.new.1 he hg)
    ((sub_size_limit ha (fun _ => Record.cube _) (fun _ => Record.cube _)
      h.old.1 g.old.1 hu hz).const_mul (c*1024))
  exact Eventually.of_forall fun n =>
    all_response_lip (z n).grid (u n).grid hc ha _ _

lemma Graph.star_limit (h : Graph c ha x s v) (hc : 0 ≤ c)
    (hu : Approaches (fun n => (u n).box) x) :
    Tendsto (fun n => (u n).site c ha) atTop (𝓝 s) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) (show Tendsto (fun n => c/2*gap (u n).box x) atTop (𝓝 0) by
      simpa using (approach_gap (fun _ => Record.cube _) h.old.1 hu).const_mul (c/2)))
  rw [Real.dist_eq]
  exact ((u n).graph _ _).value h hc

lemma Graph.out_limit (h : Graph c ha x s v) (hc : 0 ≤ c)
    (hu : Approaches (fun n => (u n).box) x) :
    Approaches (fun n => (u n).out c ha) v := by
  intro i
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨w,hw,ψ,hψ,hg⟩ := domain_compact _ (fun n => (u (φ n)).out_mem c ha)
  have ht := hφ.comp hψ.tendsto_atTop
  have g : Graph c ha x s w := ⟨h.old,hw,u ∘ (φ ∘ ψ),tendsto_at hu ht,
    (h.star_limit hc hu).comp ht,hg⟩
  have he := g.lip h hc
  rw [sub_self,show size a (0 : Box forest) = 0 by simp [size,Moment.sq,dot,slotProd],mul_zero] at he
  have hs := ae_eq_of_zero ha.open hw.1 h.new.1
    ((size_sq a (w-v)).symm.trans (by rw [he.antisymm (size_nn ..)];simp))
  exact ⟨ψ,hg.same hs i⟩


end
end OddSpin.Layer
