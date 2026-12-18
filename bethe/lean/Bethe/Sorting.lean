module
public import Bethe.TreeLimit

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


theorem Trial.vertex_max (_hx : T.Trial c x) (_hy : T.Trial c y) (v : T.V) :
    T.vertex c x v + T.vertex c y v =
    T.vertex c (x ⊔ y) v + T.vertex c (x ⊓ y) v := by
  simp only [vertex,Pi.sup_apply,Pi.inf_apply]
  rcases le_total (x v) (y v) with h|h
  · rw [sup_eq_right.mpr h,inf_eq_left.mpr h,add_comm]
  rw [sup_eq_left.mpr h,inf_eq_right.mpr h]

theorem Trial.edge_max (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c)
    (v : T.V) (i : ℕ) :
    T.edge c x v i + T.edge c y v i ≤ T.edge c (x ⊔ y) v i + T.edge c (x ⊓ y) v i := by
  have h1 {x y : T.V → ℝ} (hx : T.Trial c x) (hy : T.Trial c y) (h : x v ≤ y v) :
      T.edge c x v i + T.edge c y v i ≤ T.edge c (x ⊔ y) v i + T.edge c (x ⊓ y) v i := by
    simp only [edge,Pi.sup_apply,Pi.inf_apply,sup_eq_right.mpr h,inf_eq_left.mpr h]
    rcases le_total (x (T.move v i)) (y (T.move v i)) with he|he
    · rw [sup_eq_right.mpr he,inf_eq_left.mpr he,add_comm]
    rw [sup_eq_left.mpr he,inf_eq_right.mpr he,add_comm (K _ _ (y v) (x _))]
    exact K_monge hc (T.hw _ _) (hx.unit hc _) (hy.unit hc _) (hy.unit hc _) (hx.unit hc _) h he
  rcases le_total (x v) (y v) with h|h
  · exact h1 hx hy h
  rw [add_comm,sup_comm,inf_comm]
  exact h1 hy hx h

theorem Trial.sort (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.value c x + T.value c y ≤ T.value c (x ⊔ y) + T.value c (x ⊓ y) := by
  have h1 := hx.utility_int hc hW hf
  have h2 := hy.utility_int hc hW hf
  have h3 := (hx.maximum hy).utility_int hc hW hf
  have h4 := (hx.minimum hy).utility_int hc hW hf
  unfold value
  rw [← integral_add h1 h2,← integral_add h3 h4]
  refine integral_mono (h1.add h2) (h3.add h4) fun v => ?_
  unfold utility
  rw [add_add_add_comm, hx.vertex_max hy,add_add_add_comm (T.vertex c (x ⊔ y) v)
    (_/2),← add_div,← add_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
  unfold star
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => hx.edge_max hy hc v i

theorem Trial.mean_nn (hx : T.Trial c x) (hc : 0 < c) : 0 ≤ T.rootMean x :=
  integral_nonneg fun v => (hx.unit hc v).1

theorem Trial.mean_le (hx : T.Trial c x) (hc : 0 < c) : T.rootMean x ≤ 1 := by
  simpa [rootMean] using integral_mono (hx.integrable hc) (integrable_const (1:ℝ)) fun v => (hx.ok v).2

theorem Trial.field_value (hx : T.Trial c x) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) (ht : 0 ≤ t) :
    (T.field t ht).value c x = T.value c x + t*T.rootMean x := by
  unfold value rootMean
  rw [← integral_const_mul,← integral_add (hx.utility_int hc hW hf) ((hx.integrable hc).const_mul _)]
  refine integral_congr_ae (μ:=T.μ) (Eventually.of_forall fun v => ?_)
  change h (x v) + (T.b v+t)*x v + (1-x v)*log c + T.star (T.edge c x) v/2 = T.utility c x v + t*x v
  unfold utility vertex site;ring

theorem Trial.cut_field (hx : T.Trial c x) (hc : 0 < c)
    (hW : T.Bounded W) (d : ℕ) (ht : 0 ≤ t) :
    ((T.field t ht).cut d).value c x = (T.cut d).value c x + t*T.rootMean x :=
  (hx.cut d).field_value hc (T.cut_bounded hW d) (T.cut_cap d).finite ht

theorem value_limit (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    {X : ℕ → T.V → ℝ} (hX : ∀ n, T.Trial c (X n)) (hx : T.Trial c x)
    (ht : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v))) :
    Tendsto (fun n => T.value c (X n)) atTop (𝓝 (T.value c x)) := by
  refine tendsto_integral_of_dominated_convergence (F:=fun n => T.utility c (X n))
    (fun _ => log 2 + W + |log c| + d*W/2) (fun n => ((hX n).utility_m hc).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun v =>
      (Real.norm_eq_abs _).trans_le ((hX n).utility_abs hc hW hd v)) ?_
  filter_upwards [ht,T.ae_move ht] with v hv hu
  have h1 : Continuous (fun z => site c (T.b v) z) := by unfold site h;fun_prop
  refine ((h1.tendsto _).comp hv).add (Tendsto.div_const (tendsto_finsetSum _ ?_) _)
  intro i hi
  exact tendsto_K hc (T.hw v i) (hx.unit hc _) (hx.unit hc _) tendsto_const_nhds hv (hu i hi)
    (Eventually.of_forall fun n => ⟨T.hw v i,(hX n).unit hc v,(hX n).unit hc _⟩)

end
end Bethe.Tree
