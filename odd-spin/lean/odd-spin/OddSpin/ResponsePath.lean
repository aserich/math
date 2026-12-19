module
public import OddSpin.ClosedChord
public import OddSpin.ChordIntegral

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


open Moment Set
variable {x y w : Box forest} {a b c s t v : ℝ} {u : ℕ → Box forest}

/-- Strong continuity of the cavity response on the compact domain. -/
theorem response_path (hc : 0 ≤ c) (ha : Tiny a)
    (hu : ∀ n, u n ∈ domain) (hx : x ∈ domain) (hl : Approaches u x) :
    Approaches (fun n => R c a (u n)) (R c a x) := by
  intro i
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨z,hz,ψ,hψ,hg⟩ := domain_compact _ (fun n => mark hc ha (hu (φ n)))
  have ht := hφ.comp hψ.tendsto_atTop
  have he := le_of_tendsto_of_tendsto
    (sub_size_limit ha (fun n => (mark hc ha (hu (φ (ψ n)))).1) (fun _ => (mark hc ha hx).1)
      hz.1 (mark hc ha hx).1 hg (constant_approaches _))
    ((sub_size_limit ha (fun n => (hu (φ (ψ n))).1) (fun _ => hx.1) hx.1 hx.1
      (tendsto_at hl ht) (constant_approaches _)).const_mul (c*1024))
    (Eventually.of_forall fun n => (solution_graph hc ha (hu (φ (ψ n)))).lip
      (solution_graph hc ha hx) hc)
  rw [sub_self,show size a (0 : Box forest) = 0 by simp [size,Moment.sq,dot,slotProd],mul_zero] at he
  have hs := ae_eq_of_zero ha.open hz.1 (mark hc ha hx).1
    ((size_sq a (z-R c a x)).symm.trans (by rw [he.antisymm (size_nn ..)];simp))
  exact ⟨ψ,hg.same hs i⟩

lemma chord_cont (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain) (hy : y ∈ domain) (hw : Bdd w b) :
    ContinuousOn (fun t => leadingTerm (R c a (inter t x y)) (y-x) w) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_seqContinuous]
  intro s t ht
  have hl := inter_limit hx.1 hy.1 (fun _ => hx.1) (fun _ => hy.1)
    (constant_approaches _) (constant_approaches _) (fun n => (s n).property)
    t.property (tendsto_subtype_rng.mp ht)
  have hg := response_path hc ha (fun n => domain_mix hx hy (s n).property)
    (domain_mix hx hy t.property) hl
  exact leading_limit (fun _ => hy.1) (fun _ => hx.1)
    (fun n => (mark hc ha (domain_mix hx hy (s n).property)).1) hy.1 hx.1
    (mark hc ha (domain_mix hx hy t.property)).1 hw (constant_approaches _)
    (constant_approaches _) hg

lemma subpath (s t v : ℝ) (x y : Box forest) :
    inter v (inter s x y) (inter t x y) = inter (s+(t-s)*v) x y := by
  funext i z
  unfold inter; ring

lemma subpath_size (hst : s ≤ t) (x y : Box forest) (a : ℝ) :
    size a (inter t x y - inter s x y) = (t-s)*size a (y-x) := by
  have he : sq a (inter t x y - inter s x y) = (t-s)^2 * sq a (y-x) := by
    unfold Moment.sq dot
    rw [←tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [mul_left_comm]
    apply congrArg (Moment.weight a i * ·)
    rw [slotProd,slotProd,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [inter,Pi.sub_apply]
    ring
  rw [size,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr hst)]
  rfl

lemma subpath_form (s t : ℝ) (x y z w : Box forest) :
    leadingTerm z (inter t x y - inter s x y) w = (t-s) * leadingTerm z (y-x) w := by
  have he : slotProd (inter t x y-inter s x y) w 0 = (t-s)*slotProd (y-x) w 0 := by
    rw [slotProd,slotProd,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    simp only [inter,Pi.sub_apply]
    ring
  have hi (r : ℝ) : pair (inter t x y-inter s x y) r = (t-s)*pair (y-x) r := by
    change ((1-t)*x 0 r + t*y 0 r) - ((1-s)*x 0 r + s*y 0 r) = (t-s)*(y 0 r-x 0 r)
    ring
  have h₃ : three (pair z) (pair (inter t x y-inter s x y)) (pair w) =
      (t-s)*three (pair z) (pair (y-x)) (pair w) := by
    rw [three,three,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [hi]
    ring
  have h₄ : four (Tree.raw z 4) (pair (inter t x y-inter s x y)) (pair w) =
      (t-s)*four (Tree.raw z 4) (pair (y-x)) (pair w) := by
    rw [four,four,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [hi]
    ring
  rw [leadingTerm,he,h₃,h₄,leadingTerm]
  ring

end
end OddSpin.Layer
