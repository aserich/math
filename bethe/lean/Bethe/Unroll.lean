module
public import Bethe.UniformVertex

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph
variable {G : Graph} (M : Model G) {c W t : ℝ} {d k r n : ℕ} {x y : G.V → ℝ}


def portWeight (i : ℕ) := Function.extend (number (A:=G.Dart)) (fun z => M.w z.1) (fun _ => 0) i

@[simp] theorem portWeight_num (z : G.Dart) : M.portWeight (number z) = M.w z.1 :=
  number_inj.extend_apply _ _ _

theorem portWeight_cases (i : ℕ) : M.portWeight i = 0 ∨ ∃ z : G.Dart, M.portWeight i = M.w z.1 := by
  by_cases h : ∃ z : G.Dart, number z = i
  · obtain ⟨z,rfl⟩ := h
    exact .inr ⟨z,M.portWeight_num _⟩
  exact .inl (Function.extend_apply' _ _ _ h)

/-- The universal covering tree rooted at a uniform vertex. -/
def unroll : Bethe.Tree where
  V := G.V
  μ := equiprobable G.V
  ports := G.portSet
  move := G.stepTo
  back := G.stepBack
  b := M.b
  w _ := M.portWeight
  mp := Measurable.of_discrete
  mm _ := Measurable.of_discrete
  mr _ := Measurable.of_discrete
  mb := Measurable.of_discrete
  mw _ := Measurable.of_discrete
  hb := M.hb
  hw v i := by
    rcases M.portWeight_cases i with h|⟨z,h⟩
    · exact h.ge
    exact (M.hw z.1).trans_eq h.symm
  incidence v i h := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    simp
  reverse v i h := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa using mem_ports.mp hz
  twice v i h := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    simp
  same v i h := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    simp
  balance f _ := G.vertex_rev f

def Marks (W : ℝ) := 0 ≤ W ∧ (∀ v, M.b v ≤ W) ∧ ∀ e, M.w e ≤ W

theorem marks : ∃ W, M.Marks W := by
  obtain ⟨s,hs⟩ := (Set.finite_range M.b).bddAbove
  obtain ⟨t,ht⟩ := (Set.finite_range M.w).bddAbove
  exact ⟨max 0 (max s t),le_max_left _ _,fun v => (hs (Set.mem_range_self v)).trans
    ((le_max_left _ _).trans (le_max_right _ _)),fun e => (ht (Set.mem_range_self e)).trans
    ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem unroll_bounded (hW : M.Marks W) : M.unroll.Bounded W := by
  refine ⟨hW.1,hW.2.1,fun v i => ?_⟩
  rcases M.portWeight_cases i with h|⟨z,h⟩
  · exact h.trans_le hW.1
  exact h.trans_le (hW.2.2 z.1)

@[simp] theorem unroll_degree (v : G.V) : M.unroll.degree v = G.degree v :=
  (card_image_of_injective _ number_inj).trans (G.port_card v)

theorem unroll_cap (hd : G.bounded d) : M.unroll.Cap d :=
  fun v => (M.unroll_degree v).trans_le (hd v)

theorem unroll_finite : M.unroll.FiniteMean := by
  obtain ⟨_,hd⟩ := G.degree_cap
  exact (M.unroll_cap hd).finite

theorem unroll_integral (f : G.V → ℝ) : (∫ v, f v ∂M.unroll.μ) = (∑ v, f v) / G.n :=
  equiprobable_integral f

theorem unroll_trial : M.unroll.Trial M.c x ↔ Graph.Trial (G:=G) M.c x :=
  ⟨fun h => h.ok,fun h => ⟨(show Measurable x from Measurable.of_discrete),h⟩⟩

theorem unroll_edges (h : Graph.Trial (G:=G) M.c x) :
    (∑ v : G.V, M.unroll.star (M.unroll.edge M.c x) v)/2 =
    ∑ e, K M.c (M.w e) (x (G.left e)) (x (G.right e)) := by
  change (∑ v, ∑ i ∈ G.portSet v, K M.c (M.portWeight i) (x v) (x (G.stepTo v i)))/2 = _
  rw [G.vertex_sum (fun v i => K M.c (M.portWeight i) (x v) (x (G.stepTo v i))),
    Fintype.sum_prod_type,Finset.sum_div]
  refine sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool,portWeight_num,stepTo_num,src_left,src_right,dst_left,dst_right]
  rw [K_symm M.hc (M.hw e) ((h (G.right e)).unit M.hc) ((h (G.left e)).unit M.hc)]
  ring

theorem unroll_value (h : Graph.Trial (G:=G) M.c x) :
    M.unroll.value M.c x = G.value M.c M.b M.w x := by
  refine (M.unroll_integral (M.unroll.utility M.c x)).trans ?_
  change (∑ v : G.V, (site M.c (M.b v) (x v) + M.unroll.star (M.unroll.edge M.c x) v / 2)) / G.n = _
  rw [sum_add_distrib]
  erw [← Finset.sum_div,M.unroll_edges h];rfl

theorem unroll_best : M.unroll.best M.c = M.bethe := by
  have he : M.unroll.values M.c = G.scores M.c M.b M.w := by
    ext s
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.ok,(M.unroll_value hx.ok).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,M.unroll_trial.mpr hx,M.unroll_value hx⟩
  rw [Bethe.Tree.best,he];rfl

theorem unroll_bethe : M.unroll.bethe M.c = M.bethe := by
  obtain ⟨W,hW⟩ := M.marks
  rw [Bethe.Tree.bethe_eq M.hc (M.unroll_bounded hW),Bethe.Tree.optimum_best M.hc
    (M.unroll_bounded hW) M.unroll_finite,M.unroll_best]

end
end Bethe.Model
