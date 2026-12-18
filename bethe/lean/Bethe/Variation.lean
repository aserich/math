module
public import Bethe.Ports

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

variable {G : Graph} (M : Model G) {x y : G.V → ℝ} {t : ℝ}

def mixed (x y : G.V → ℝ) (z : G.Dart) := incoming M.c (M.w z.1) (y (G.src z))
  (if z.2 then x (G.dst z) else y (G.dst z))

def vary (x : G.V → ℝ) (i : G.V) (t : ℝ) (j : G.V) := if j = i then t else x j

theorem vary_trial (hx : Trial (G:=G) M.c x) (i : G.V) (ht : Allowed M.c t) :
    Trial (G:=G) M.c (vary x i t) := by
  intro j;unfold vary;split;exact ht;exact hx _

theorem vary_bulk (x : G.V → ℝ) (i : G.V) (t : ℝ) :
    G.bulk M.c M.b x - G.bulk M.c M.b (vary x i t) =
    site M.c (M.b i) (x i) - site M.c (M.b i) t := by
  rw [bulk,bulk,← sum_sub_distrib,sum_eq_single i]
  · simp [vary]
  · exact fun j _ h => by simp [vary,h]
  simp

theorem mixed_bound (hx : Trial (G:=G) M.c x) (hy : Trial (G:=G) M.c y) (e : G.E) :
    K M.c (M.w e) (x (G.left e)) (x (G.right e)) - K M.c (M.w e) (y (G.left e)) (y (G.right e)) ≤
      (x (G.left e)-y (G.left e))*M.mixed x y (e,true) +
      (x (G.right e)-y (G.right e))*M.mixed x y (e,false) := by
  have h1 := edge_support M.hc (M.hw e) ((hy (G.left e)).unit M.hc)
    ((hx (G.right e)).unit M.hc) ((hx (G.left e)).unit M.hc)
  have h2 := edge_support₂ M.hc (M.hw e) ((hy (G.left e)).unit M.hc)
    ((hy (G.right e)).unit M.hc) ((hx (G.right e)).unit M.hc)
  simp only [mixed,src_left,dst_left,src_right,dst_right,ite_true,Bool.false_eq_true,ite_false]
  linarith only [h1,h2]

theorem vary_edge (hx : Trial (G:=G) M.c x) (i : G.V) (ht : Allowed M.c t) :
    (∑ e, K M.c (M.w e) (x (G.left e)) (x (G.right e))) -
    (∑ e, K M.c (M.w e) (vary x i t (G.left e)) (vary x i t (G.right e))) ≤
      (x i-t) * G.star i (M.mixed x (vary x i t)) := by
  rw [← sum_sub_distrib,star_split,Finset.mul_sum]
  refine sum_le_sum fun e _ => (M.mixed_bound hx (M.vary_trial hx i ht) e).trans_eq ?_
  rw [mul_add]
  have hh (v : G.V) (k : ℝ) : (x v - vary x i t v)*k =
      (x i-t)*(if v=i then k else 0) := by by_cases h : v=i <;> simp [vary,h]
  rw [hh,hh]

def fieldTest (x : G.V → ℝ) (i : G.V) (t : ℝ) :=
  M.b i + G.star i (M.mixed x (vary x i t))

theorem field_at (x : G.V → ℝ) (i : G.V) :
    M.fieldTest x i (x i) = M.b i + G.star i (fun z =>
      incoming M.c (M.w z.1) (x (G.src z)) (x (G.dst z))) := by
  have he : vary x i (x i) = x := by funext j;by_cases h : j=i <;> simp [vary,h]
  simp only [fieldTest,he]
  exact congrArg (fun f => M.b i + G.star i f) (show M.mixed x x = _ from by funext z;simp [mixed])

theorem field_lower (hx : Trial (G:=G) M.c x) {i : G.V} (h : x i = floorProb M.c) :
    0 ≤ M.fieldTest x i (x i) := by
  rw [field_at]
  refine add_nonneg (M.hb _) (sum_nonneg ?_)
  intro z hz
  rw [mem_ports.mp hz,h]
  exact floor_incoming M.hc (M.hw _) (hx _)

theorem field_continuous (hx : Trial (G:=G) M.c x) (i : G.V) :
    ContinuousWithinAt (M.fieldTest x i) (Set.Icc (floorProb M.c) 1) (x i) := by
  let l := 𝓝[Set.Icc (floorProb M.c) 1] (x i)
  have hv (j : G.V) : Tendsto (fun t => vary x i t j) l (𝓝 (x j)) := by
    by_cases h : j=i
    · subst j; simp only [vary,ite_true]; exact tendsto_id.mono_left nhdsWithin_le_nhds
    simp only [vary,ite_eq_right h];exact tendsto_const_nhds
  have hm (z : G.Dart) : Tendsto (fun t => M.mixed x (vary x i t) z) l
      (𝓝 (incoming M.c (M.w z.1) (x (G.src z)) (x (G.dst z)))) := by
    have hg : Tendsto (fun t => if z.2 then x (G.dst z) else vary x i t (G.dst z)) l
        (𝓝 (x (G.dst z))) := by
      by_cases hz : z.2 = true
      · simp only [ite_eq_left hz];exact tendsto_const_nhds
      simp only [ite_eq_right hz];exact hv _
    refine tendsto_incoming M.hc (M.hw _) ((hx _).unit M.hc) ((hx _).unit M.hc)
      tendsto_const_nhds (hv _) hg ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨M.hw _,((M.vary_trial hx i ht) _).unit M.hc,?_⟩
    split
    · exact (hx _).unit M.hc
    exact ((M.vary_trial hx i ht) _).unit M.hc
  unfold ContinuousWithinAt
  rw [field_at]
  exact (tendsto_finsetSum (G.ports i) (fun z _ => hm z)).const_add _

variable {M}

theorem Optimizer.stationary (h : M.Optimizer x) (i : G.V) :
    x i = spin M.c (M.b i + G.star i (fun z =>
      incoming M.c (M.w z.1) (x (G.src z)) (x (G.dst z)))) := by
  rw [← field_at]
  apply equilibrium M.hc (h.1 i) _ (M.field_continuous h.1 i) (M.field_lower h.1)
  intro z hz h1
  have hu := h.raw_max (M.vary_trial h.1 i hz)
  have h2 := M.vary_bulk x i z
  have h3 := M.vary_edge h.1 i hz
  have h4 := site_support M.hc (M.b i) ((h.1 i).unit M.hc) (hz.pos M.hc) h1
  unfold fieldTest
  linarith only [hu,h2,h3,h4]

theorem Optimizer.interior (h : M.Optimizer x) (i : G.V) : 0 < x i ∧ x i < 1 := by
  rw [h.stationary i]
  exact ⟨spin_pos M.hc _,spin_lt M.hc _⟩

end
end Bethe.Model
