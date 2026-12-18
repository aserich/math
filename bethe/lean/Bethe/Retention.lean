module
public import Bethe.Touched

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph
variable {G : Graph} (M : Model G) {c W t : ℝ} {d k r n : ℕ} {x y : G.V → ℝ}


def touched (d : ℕ) : Finset G.V := univ.filter (fun v => M.unroll.hit d v)

theorem port_kept (z : G.Dart) (d : ℕ) :
    M.unroll.keep d (G.src z) (number z) ↔ z.1 ∈ G.kept d := by
  change M.unroll.degree (G.src z) ≤ d ∧ M.unroll.degree (G.stepTo _ (number z)) ≤ d ↔ _
  rw [G.stepTo_num,M.unroll_degree,M.unroll_degree,dart_kept]

theorem in_touched (z : G.Dart) (h : z.1 ∉ G.kept d) : G.src z ∈ M.touched d := by
  refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
  have h1 : number z ∈ M.unroll.ports (G.src z) := (G.num_port _ _).mpr rfl
  rw [← he] at h1
  exact h ((M.port_kept _ _).mp (mem_filter.mp h1).2)

theorem touch_end (d : ℕ) : EndsIn (G:=G) (univ \ G.kept d) (M.touched d) := by
  intro e he
  exact ⟨M.in_touched (e,true) (mem_sdiff.mp he).2,M.in_touched (e,false) (mem_sdiff.mp he).2⟩

theorem affected (d : ℕ) :
    M.unroll.affected d = ((M.touched d).card:ℝ) / G.n := by
  refine (M.unroll_integral (M.unroll.cost d)).trans ?_
  change (∑ v : G.V, if M.unroll.hit d v then (1:ℝ) else 0) / G.n = _
  erw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem lost (d : ℕ) :
    M.pressure ≤ (M.retain (G.kept d)).pressure ∧
    (M.retain (G.kept d)).pressure ≤ M.pressure + M.unroll.affected d * log (1+M.c) ∧
    M.bethe ≤ (M.retain (G.kept d)).bethe ∧
    (M.retain (G.kept d)).bethe ≤ M.bethe + M.unroll.affected d * log (1+M.c) := by
  rw [M.affected,M.retain_pressure]
  have h := M.delete_pressure _ (M.touch_end d)
  exact ⟨h.1,h.2,M.bethe_retain _,M.retain_bound (M.touch_end d)⟩

theorem retained_sum {A : Type*} [AddCommMonoid A] (d : ℕ) (f : G.V → ℕ → A) :
    (∑ v : G.V, ∑ i ∈ (M.unroll.cut d).ports v, f v i) =
      ∑ z : G.Dart, if z.1 ∈ G.kept d then f (G.src z) (number z) else 0 := by
  change (∑ v, ∑ i ∈ (G.portSet v).filter (M.unroll.keep d v), f v i) = _
  simp only [sum_filter]
  rw [G.vertex_sum (fun v i => if M.unroll.keep d v i then f v i else 0)]
  exact sum_congr rfl fun z _ => if_congr (M.port_kept z d) rfl rfl

theorem retained_edges (h : Trial (G:=G) M.c x) (d : ℕ) :
    (∑ v : G.V, (M.unroll.cut d).star ((M.unroll.cut d).edge M.c x) v)/2 =
    ∑ e ∈ G.kept d, K M.c (M.w e) (x (G.left e)) (x (G.right e)) := by
  change (∑ v : G.V, ∑ i ∈ (M.unroll.cut d).ports v,
    K M.c (M.portWeight i) (x v) (x (G.stepTo v i)))/2 = _
  rw [M.retained_sum d (fun v i => K M.c (M.portWeight i) (x v) (x (G.stepTo v i))),
    Fintype.sum_prod_type,Finset.sum_div,← sum_filter_of_ne (s:=univ) (p:=fun e => e ∈ G.kept d) _]
  · simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun e he => ?_
    simp only [Fintype.sum_bool,he,ite_true,portWeight_num,stepTo_num,src_left,src_right,dst_left,dst_right]
    rw [K_symm M.hc (M.hw e) ((h (G.right e)).unit M.hc) ((h (G.left e)).unit M.hc)]
    ring
  intro e _ he
  by_contra hn
  simp [hn] at he

theorem cut_value (h : Trial (G:=G) M.c x) (d : ℕ) :
    (M.unroll.cut d).value M.c x = M.valOn (G.kept d) x := by
  refine (M.unroll_integral ((M.unroll.cut d).utility M.c x)).trans ?_
  change (∑ v : G.V, (site M.c (M.b v) (x v) +
    (M.unroll.cut d).star ((M.unroll.cut d).edge M.c x) v / 2)) / G.n = _
  rw [sum_add_distrib]
  erw [← Finset.sum_div,M.retained_edges h];rfl

theorem cut_best (d : ℕ) : (M.unroll.cut d).best M.c = (M.retain (G.kept d)).bethe := by
  let F := G.kept d
  have he : (M.unroll.cut d).values M.c = (G.keepEdges F).scores M.c M.b (M.retain F).w := by
    ext s
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.ok,(M.retain_value F x).trans (M.cut_value hx.ok d).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,(M.unroll_trial.mpr hx).cut d,(M.cut_value hx d).trans (M.retain_value F x).symm⟩
  rw [Bethe.Tree.best,he];rfl

end
end Bethe.Model
