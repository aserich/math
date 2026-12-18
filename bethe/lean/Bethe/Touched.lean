module
public import Bethe.Unroll
public import Bethe.PruneGraph

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Tree
variable {T S : Tree} {P : Paint} {U : ℕ → Tree} {c W δ ε s t : ℝ} {d r : ℕ} {Q : Palette}
    {v : T.V} {u : S.V}


def hit (T : Tree) (d : ℕ) (v : T.V) := (T.cut d).ports v ≠ T.ports v
def cost (T : Tree) (d : ℕ) (v : T.V) : ℝ := if T.hit d v then 1 else 0
def affected (T : Tree) (d : ℕ) := ∫ v, T.cost d v ∂T.μ

theorem cost_m (T : Tree) (d : ℕ) : Measurable (T.cost d) :=
  Measurable.ite (measurableSet_eq_fun (T.cut d).mp T.mp).compl measurable_const measurable_const

theorem cost_abs (T : Tree) (d : ℕ) (v : T.V) : |T.cost d v| ≤ 1 := by unfold cost;split <;> norm_num

theorem hit_iff (T : Tree) (d : ℕ) (v : T.V) :
    T.hit d v ↔ (T.cut d).degree v ≠ T.degree v := by
  exact not_congr ⟨fun h => congrArg Finset.card h,fun h =>
    eq_of_subset_of_card_le (T.cut_sub d v) h.ge⟩

theorem cost_match (d : ℕ) (he : T.code P 1 v = S.code P 1 u) :
    T.cost d v = S.cost d u := by
  unfold cost
  rw [hit_iff,hit_iff,(code_base he).2,(code_base (code_cut (r:=0) d he)).2]

theorem affected_limit (T : Tree) : Tendsto T.affected atTop (𝓝 0) := by
  have ht : Tendsto T.affected atTop (𝓝 (∫ _v, (0:ℝ) ∂T.μ)) := by
    refine tendsto_integral_of_dominated_convergence (F:=T.cost) (fun _ => 1)
      (fun n => (T.cost_m n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (T.cost_abs n v))
      (Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_)
    filter_upwards [T.cut_eventual v] with d h
    exact (ite_eq_right (show ¬T.hit d v from fun he => he h)).symm
  simpa using ht

theorem Local.affected (h : T.Local U W) (d : ℕ) :
    Tendsto (fun n => (U n).affected d) atTop (𝓝 (T.affected d)) := by
  obtain ⟨P,_,ho⟩ := h 1 one_pos
  exact ho.integral (H:=fun _ => True) trivial (fun _ => trivial) 1
    (fun S _ => S.cost d) (fun S _ => S.cost_abs d)
    (fun _ _ _ _ _ _ e => cost_match d e)

end Tree
namespace Graph
variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


def kept (G : Graph) (d : ℕ) :=
  univ.filter (fun e => G.degree (G.left e) ≤ d ∧ G.degree (G.right e) ≤ d)

theorem mem_kept : e ∈ G.kept d ↔ G.degree (G.left e) ≤ d ∧ G.degree (G.right e) ≤ d := by
  simp [kept]

theorem dart_kept {z : G.Dart} :
    z.1 ∈ G.kept d ↔ G.degree (G.src z) ≤ d ∧ G.degree (G.dst z) ≤ d := by
  obtain ⟨e,_|_⟩ := z
  · exact mem_kept.trans and_comm
  exact mem_kept

theorem kept_cap (G : Graph) (d : ℕ) : (G.keepEdges (G.kept d)).bounded d := by
  intro v
  rw [sub_degree]
  by_cases h : G.degree v ≤ d
  · exact (sum_le_sum_of_subset (subset_univ _)).trans h
  rw [sum_eq_zero (fun e he => ?_)]
  · exact Nat.zero_le _
  by_contra! h0
  rcases inc_pos.mp (Nat.pos_of_ne_zero h0) with hl|hr
  · exact h (hl ▸ (mem_kept.mp he).1)
  exact h (hr ▸ (mem_kept.mp he).2)

end Graph
end
end Bethe
