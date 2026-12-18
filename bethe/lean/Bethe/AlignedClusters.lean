module
public import Bethe.SheetComponents

@[expose] public section
namespace Bethe.Graph.Span
noncomputable section
open Finset Real Cube
open scoped Classical

variable {G : Graph} {m : ℕ} [NeZero m] {σ : G.Sheets m}
  {F : Finset G.E} {g : G.V → Equiv.Perm (Fin m)}

variable {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

theorem log_cost (hc : 0 < c) (b : G.V → ℝ) (A : Finset G.E) :
    log (G.clusters c b A) =
      ∑ v, log (exp (∑ u ∈ G.comp A v, b u) + c) / (G.comp A v).card := by
  rw [clusters,Real.log_prod (fun _ _ => by positivity)]
  exact sum_components A (fun C => log (exp (∑ u ∈ C, b u) + c))

/-- After the spanning step the weight of the clusters factors into sheet
weights. This argument permits fields and does not divide by edge weights. -/
theorem Aligned.factor (h : Aligned σ F g) (hc : 0 < c) (b : G.V → ℝ)
    (X : G.E → Fin m → Bool) :
    (G.lift σ).clusters c (b ∘ Prod.fst) (keep F X) =
      ∏ i, G.clusters c b (mask (rows F g X i)) := by
  apply Real.log_injOn_pos (clusters_pos hc _ _) (prod_pos fun _ _ => clusters_pos hc _ _)
  rw [log_cost hc,Real.log_prod (fun i _ => (clusters_pos hc _ _).ne')]
  simp_rw [log_cost hc]
  let L := G.lift σ
  let f := fun z : G.V × Fin m =>
    log (exp (∑ u ∈ L.comp (keep F X) z, (b ∘ Prod.fst) u) + c) / (L.comp (keep F X) z).card
  change (∑ z, f z) = _
  rw [Fintype.sum_prod_type,sum_comm (s:=univ) (t:=(univ : Finset G.V))]
  apply sum_congr rfl
  intro v _
  rw [← Equiv.sum_comp (g v) (fun k => f (v,k))]
  refine sum_congr rfl fun i _ => ?_
  change log (exp (∑ u ∈ (G.lift σ).comp (keep F X) (sect (G:=G) g i v), (b ∘ Prod.fst) u)
    + c) / ((G.lift σ).comp (keep F X) (sect (G:=G) g i v)).card = _
  rw [h.comp X i v, card_image_of_injective _ (sect_inj g i),
    sum_image (sect_inj g i).injOn]
  rfl

theorem layer_clusters (σ : G.Sheets m) (hc : 0 < c) (hb : 0 ≤ b)
    (X : G.E → Fin m → Bool) :
    (G.lift σ).clusters c (b ∘ Prod.fst) (flat X) ≤
      ∏ i, G.clusters c b (mask (layer X i)) := by
  obtain ⟨F,g,_,hg,hs⟩ := spanning σ (fun e => Cube.count (X e)) univ
  have hh : keep F X ⊆ flat X := filter_subset _ _
  refine (clusters_anti (G:=G.lift σ) hc (b:=b ∘ Prod.fst) (fun z => hb z.1) hh).trans ?_
  rw [hg.factor hc b X]
  refine (sorted_product (fun x => (clusters_pos hc b (mask x)).le) (clusters_cube hc hb)
    (rows F g X)).trans_eq ?_
  apply prod_congr rfl
  intro i _
  rw [sorted_rows,clusters,clusters,comps_threshold (fun e => hs e (mem_univ _))]
  congr 2

theorem layer_weights (σ : G.Sheets m) (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (X : G.E → Fin m → Bool) :
    (G.lift σ).weight c (b ∘ Prod.fst) (w ∘ Prod.fst) (flat X) ≤
      ∏ i, G.weight c b w (mask (layer X i)) := by
  unfold weight
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (layer_clusters σ hc hb X)
    (show 0 ≤ ∏ z ∈ flat X, w z.1 from prod_nonneg (fun z _ => hw z.1)) |>.trans_eq
       (congrArg (· * ∏ i, G.clusters c b (mask (layer X i))) (flat_prod w X))

end
end Bethe.Graph.Span
