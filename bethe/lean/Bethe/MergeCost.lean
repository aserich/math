module
public import Bethe.Accounting

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

variable {c : ℝ} {b : G.V → ℝ} {D : Finset G.E}

def EndsIn (D : Finset G.E) (S : Finset G.V) :=
  ∀ e ∈ D, G.left e ∈ S ∧ G.right e ∈ S

theorem EndsIn.smaller (h : EndsIn (G:=G) D S) (h' : A ⊆ D) : EndsIn (G:=G) A S :=
  fun _ ha => h _ (h' ha)

theorem EndsIn.comp (h : EndsIn (G:=G) D S) (hi : G.comp A v ∉ S.image (G.comp A)) :
    G.comp (A ∪ D) v = G.comp A v := by
  refine Subset.antisymm (fun i hh => mem_comp.mpr ?_) (comp_mono _ subset_union_left)
  have h1 (i : G.V) (hi' : i ∈ S) : ¬G.conn A v i :=
    fun hh => hi (mem_image.mpr ⟨i,hi',hh.comp_eq.symm⟩)
  apply ((mem_comp.mp hh).closed (S:=G.conn A v) ?_).mp (.refl _)
  intro e he
  rcases mem_union.mp he with ha|hd
  · exact ⟨fun hc => hc.trans (.edge ha),fun hc => hc.trans (conn.edge ha).symm⟩
  exact iff_of_false (h1 _ (h _ hd).1) (h1 _ (h _ hd).2)

def residue (c : ℝ) (b : G.V → ℝ) (U : Finset G.V) :=
  log (exp (∑ i ∈ U, b i) + c) - ∑ i ∈ U, b i

theorem residue_nn (hc : 0 < c) (b : G.V → ℝ) (U : Finset G.V) :
    0 ≤ residue (G:=G) c b U :=
  sub_nonneg.mpr ((log_exp _).symm.trans_le
    (log_le_log (exp_pos _) (le_add_of_nonneg_right hc.le)))

theorem residue_le (hc : 0 < c) (hb : 0 ≤ b) (U : Finset G.V) :
    residue (G:=G) c b U ≤ log (1+c) := by
  rw [residue,sub_le_iff_le_add,add_comm (log (1+c))]
  let z := ∑ i ∈ U, b i
  have hz : 1 ≤ exp z := one_le_exp_iff.mpr (sum_nonneg fun i _ => hb i)
  have ht : exp z+c ≤ exp z*(1+c) := by
    linarith only [mul_le_mul_of_nonneg_right hz hc.le]
  have h := log_le_log (by positivity) ht
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at h
  exact h

theorem log_clusters (hc : 0 < c) (b : G.V → ℝ) (A : Finset G.E) :
    log (G.clusters c b A) =
    (∑ C ∈ G.comps A, residue (G:=G) c b C) + ∑ i, b i := by
  rw [clusters,Real.log_prod (fun _ _ => by positivity),block_sum A (fun i _ => b i),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sub_add_cancel _ _).symm

theorem merge_cost (hc : 0 < c) (hb : 0 ≤ b) (h : EndsIn (G:=G) D S) (A : Finset G.E) :
    log (G.clusters c b A) ≤ log (G.clusters c b (A ∪ D)) + S.card * log (1+c) := by
  let U := S.image (G.comp A)
  have hs : U ⊆ G.comps A := image_subset_image (subset_univ _)
  have he : G.comps A \ U ⊆ G.comps (A ∪ D) := by
    intro C hC
    obtain ⟨hC,h0⟩ := mem_sdiff.mp hC
    obtain ⟨v,_,rfl⟩ := mem_image.mp hC
    exact mem_image.mpr ⟨v,mem_univ _,h.comp h0⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=residue (G:=G) c b)
    he (fun _ _ _ => residue_nn hc b _)
  have h2 : ∑ C ∈ U, residue (G:=G) c b C ≤ S.card*log (1+c) := by
    refine (sum_le_sum (s:=U) fun C _ => residue_le hc hb C).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
      (log_nonneg (le_add_of_nonneg_right hc.le))
  rw [log_clusters hc,log_clusters hc,← sum_sdiff hs]
  linarith only [h1,h2]

theorem clusters_bound (hc : 0 < c) (hb : 0 ≤ b) (h : EndsIn (G:=G) D S) (A : Finset G.E) :
    G.clusters c b A ≤ G.clusters c b (A ∪ D) * exp (S.card * log (1+c)) := by
  have he := exp_le_exp.mpr (merge_cost hc hb h A)
  rwa [exp_add,exp_log (clusters_pos hc b _),exp_log (clusters_pos hc b _)] at he

end
end Bethe.Graph
