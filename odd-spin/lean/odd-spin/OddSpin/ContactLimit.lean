module
public import OddSpin.StarLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Strict contact survives the completion -/
open Moment Set
variable {s d c a : ℝ} {ha : Tiny a} {x y v w : Box forest}

lemma simultaneous (hx : x ∈ domain) (hy : y ∈ domain) :
    ∃ (M : ℕ → List ℝ) (_hM : ∀ n, ordered (M n)) (u z : ∀ n, Mark (M n)),
      Approaches (fun n => vec (u n)) x ∧ Approaches (fun n => vec (z n)) y := by
  obtain ⟨u,hu⟩ := hx.2.2
  obtain ⟨z,hz⟩ := hy.2.2
  choose M g _ e f using fun n => merge_grids (u n).grid (z n).grid
  let E (n : ℕ) := Classical.choice (e n)
  let D (n : ℕ) := Classical.choice (f n)
  refine ⟨M,g,fun n => (E n).refine ((u n).mark),fun n => (D n).refine ((z n).mark),?_,?_⟩
  · exact fun i => (hu i).congr' (Eventually.of_forall
      fun n => (dist_congr ((E n).same (g n) _) _ _).symm)
  · exact fun i => (hz i).congr' (Eventually.of_forall
      fun n => (dist_congr ((D n).same (g n) _) _ _).symm)

lemma Graph.on_mesh {M : ℕ → List ℝ} (h : Graph c ha x s v) (hc : 0≤c)
    (hM : ∀ n, ordered (M n)) {X : ∀ n, Mark (M n)}
    (hu : Approaches (fun n => vec (X n)) x) :
    Tendsto (fun n => Layer.value c ha (X n)) atTop (𝓝 s) ∧
    Approaches (fun n => reply c ha (X n)) v :=
  ⟨h.star_limit (u:=fun n => ⟨_,hM n,X n⟩) hc hu,
    h.out_limit (u:=fun n => ⟨_,hM n,X n⟩) hc hu⟩

lemma Graph.touch (h : Graph c ha x s v) (g : Graph c ha y d w) (hc : 0≤c)
    {M : ℕ → List ℝ} (hM : ∀ n, ordered (M n)) {X Y : ∀ n, Mark (M n)}
    (hu : Approaches (fun n => vec (X n)) x) (hz : Approaches (fun n => vec (Y n)) y) :
    Tendsto (fun n => tangentGap c ha (X n) (Y n)) atTop (𝓝 (s-c/2*dot a v (y-x)-d)) := by
  obtain ⟨hs,hh⟩ := h.on_mesh hc hM hu
  have hl := dot_limit ha (fun _ => reply_cube ..) (fun _ => vec_cube _) h.new.1 g.old.1 hh hz
  have hr := dot_limit ha (fun _ => reply_cube ..) (fun _ => vec_cube _) h.new.1 h.old.1 hh hu
  have eq (x y v : Box forest) (hx : Cube x) (hy : Cube y) (hv : Cube v) :
      dot a v (y-x) = dot a v y - dot a v x := by
    rw [dot_comm,dot_sub ha.open hy hx hv,dot_comm a y,dot_comm a x]
  simp only [tangentGap,eq _ _ _ h.old.1 g.old.1 h.new.1,
    eq _ _ _ (vec_cube _) (vec_cube _) (reply_cube ..)]
  exact (hs.sub ((hl.sub hr).const_mul _)).sub (g.on_mesh hc hM hz).1

theorem Graph.contact (h : Graph c ha x s v) (g : Graph c ha y d w) (hc : 0<c) :
    d ≤ s-c/2*dot a v (y-x) ∧ (s-c/2*dot a v (y-x) ≤ d → Same y x) := by
  obtain ⟨M,hM,X,Y,hu,hz⟩ := simultaneous h.old g.old
  have ht := h.touch g hc.le hM hu hz
  have hl : d ≤ s-c/2*dot a v (y-x) := sub_nonneg.mp (ge_of_tendsto ht
    (Eventually.of_forall fun n => sub_nonneg.mpr (support_end (hM n) hc.le ha (X n) (Y n))))
  refine ⟨hl,fun he => ?_⟩
  rw [hl.antisymm he,sub_self] at ht
  have hp := ha.1
  have hd : 0 < (intensity c a:ℝ) := by rw [rate_eq hc.le]; positivity
  have hs : Tiny (a^2) := ⟨by positivity,by nlinarith [ha.2]⟩
  have hh := ((sub_size_limit hs (fun _ => vec_cube _) (fun _ => vec_cube _)
    g.old.1 h.old.1 hz hu).pow 2).const_mul (a^4/2)
  simp only [size_sq] at hh
  have hm := Join.no_discrepancy hd ht
    (fun n t hh => contact_cost (hM n) hc.le ha (X n) (Y n) hh)
    (fun _ => mul_nonneg (by positivity) (sq_nonneg' ..))
  exact ae_eq_of_zero hs.open g.old.1 h.old.1 ((mul_eq_zero.mp
    (tendsto_nhds_unique hh hm)).resolve_left (by positivity))

def solution (c a : ℝ) (x : Box forest) : ℝ × Box forest := by
  classical
  exact if h : 0 ≤ c ∧ Tiny a ∧ x ∈ domain then
    Classical.choose (show ∃ y : ℝ × Box forest, Graph c h.2.1 x y.1 y.2 from by
      obtain ⟨s,v,g⟩ := graph_exists h.1 h.2.1 h.2.2
      exact ⟨(s,v),g⟩)
    else (0,0)

def S (c a : ℝ) (x : Box forest) := (solution c a x).1
def R (c a : ℝ) (x : Box forest) := (solution c a x).2

theorem solution_graph (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain) :
    Graph c ha x (S c a x) (R c a x) := by
  unfold S R solution
  rw [dite_eq_left (show 0≤c ∧ Tiny a ∧ x ∈ domain from ⟨hc,ha,hx⟩)]
  exact Classical.choose_spec (p:=fun y : ℝ × Box forest => Graph c ha x y.1 y.2) _

lemma mark (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain) : R c a x ∈ domain :=
  (solution_graph hc ha hx).new

theorem tangent (hc : 0<c) (ha : Tiny a) :
    SupPlane domain c a (S c a) (R c a) :=
  fun _ hx _ hy => ((solution_graph hc.le ha hx).contact (solution_graph hc.le ha hy) hc).1


end
end OddSpin.Layer
