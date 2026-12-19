module
public import OddSpin.MovingMark

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A relative Hessian estimate on the closed moment domain

The witness of the mean value theorem can depend on both endpoints,
the amplitude and the direction. Compactness is used only after the
mesh-independent error has been obtained.
-/
open Set Moment
variable {x y w : Box forest} {a b c t : ℝ}

set_option maxHeartbeats 800000 in
theorem closed_chord (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain)
    (hy : y ∈ domain) (hw : Bdd w b) :
    ∃ t ∈ Icc (0:ℝ) 1, |dot a (R c a y - R c a x) w -
      c*leadingTerm (R c a (inter t x y)) (y-x) w| ≤
        (c*73728*a)*size a (y-x)*size a w := by
  obtain ⟨M,hM,X,Y,h,g⟩ := simultaneous hx hy
  choose s hs he using fun n => poisson_response (hM n) hc ha (X n) (Y n) hw
  obtain ⟨t,φ,hφ,hv⟩ := CompactSpace.tendsto_subseq
    (fun n => (⟨s n,Ioo_subset_Icc_self (hs n)⟩ : Icc (0:ℝ) 1))
  have ht : Tendsto (s ∘ φ) atTop (𝓝 t.val) := (continuous_subtype_val.tendsto t).comp hv
  have hv := intermediate hc ha hx hy (fun n => hM (φ n))
    (X:=fun n => X (φ n)) (Y:=fun n => Y (φ n)) (tendsto_at h hφ.tendsto_atTop)
    (tendsto_at g hφ.tendsto_atTop) (s:=s ∘ φ) (fun n => hs (φ n)) t.property ht
  have hl := leading_limit (fun n => vec_cube (Y (φ n))) (fun n => vec_cube (X (φ n)))
    (fun _ => middle_cube ..) hy.1 hx.1 (mark hc ha (domain_mix hx hy t.property)).1 hw
    (tendsto_at g hφ.tendsto_atTop) (tendsto_at h hφ.tendsto_atTop) hv
  have hd := weak_diff ha (mark hc ha hy).1 (mark hc ha hx).1
    (fun n => reply_cube c ha (Y n)) (fun n => reply_cube c ha (X n))
    ((solution_graph hc ha hy).on_mesh hc hM g).2
    ((solution_graph hc ha hx).on_mesh hc hM h).2 hw
  have hn := sub_size_limit ha (fun n => vec_cube (Y n)) (fun n => vec_cube (X n)) hy.1 hx.1 g h
  refine ⟨t.val,t.property,le_of_tendsto_of_tendsto
    (((hd.comp hφ.tendsto_atTop).sub (hl.const_mul c)).abs)
    (((hn.comp hφ.tendsto_atTop).const_mul (c*73728*a)).mul_const (size a w)) ?_⟩
  rw [mul_assoc c 73728 a]
  exact Eventually.of_forall fun n => he (φ n)


end
end OddSpin.Layer
