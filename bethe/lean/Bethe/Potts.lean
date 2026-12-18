module
public import Bethe.Clusters

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable (G : Graph) {X : Type} [Fintype X] [DecidableEq X] (plus : X) (b : G.V → ℝ) (w : G.E → ℝ)

/-- Marked integer-color partition function, including loops and parallel bonds. -/
def potts := ∑ σ : G.V → X, exp (∑ i, if σ i = plus then b i else 0) *
   ∏ e : G.E, (1 + if σ (G.left e) = σ (G.right e) then w e else 0)

def solid (A : Finset G.E) (σ : G.V → X) :=
  ∀ e ∈ A, σ (G.left e) = σ (G.right e)

def cluster (A : Finset G.E) (v : G.V) : ↥(G.comps A) :=
  ⟨G.comp A v,comp_mem A v⟩

theorem cluster_onto (A : Finset G.E) : Function.Surjective (G.cluster A) := by
  intro c
  obtain ⟨v,_,hv⟩ := mem_image.mp c.property
  exact ⟨v,Subtype.ext hv⟩

theorem solid_image (A : Finset G.E) :
    univ.filter (G.solid (X:=X) A) =
      univ.image (fun σ : ↥(G.comps A) → X => σ ∘ G.cluster A) := by
  ext σ
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · intro h
    have he : Function.FactorsThrough σ (G.cluster A) := by
      intro u v huv
      have hc : G.conn A u v := comp_eq_iff.mp (congrArg Subtype.val huv)
      exact (hc.closed (S := fun z => σ u = σ z) (fun e he => by rw [h e he])).mp rfl
    let f := Function.surjInv (G.cluster_onto A)
    exact ⟨σ ∘ f,funext fun v => he (Function.surjInv_eq _ _)⟩
  rintro ⟨τ,rfl⟩ e he
  exact congrArg τ (Subtype.ext (conn.edge he).comp_eq)

omit [Fintype X] in
theorem cluster_bias (A : Finset G.E) (σ : ↥(G.comps A) → X) :
    (∑ i : G.V, if σ (G.cluster A i) = plus then b i else 0) =
      ∑ C : ↥(G.comps A), if σ C = plus then ∑ i ∈ C.val, b i else 0 := by
  rw [← sum_fiberwise univ (G.cluster A)]
  apply sum_congr rfl
  intro C _
  have hf : univ.filter (fun v => G.cluster A v = C) = C.val := by
    simp only [cluster,Subtype.ext_iff]
    exact fiber C.property
  rw [hf]
  by_cases h : σ C = plus
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro i hi
    rw [show G.cluster A i = C from Subtype.ext ((mem_block C.property).mp hi),ite_eq_left h]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro i hi
  rw [show G.cluster A i = C from Subtype.ext ((mem_block C.property).mp hi),ite_eq_right h]

theorem color_factor (s : ℝ) :
    (∑ x : X, exp (if x = plus then s else 0)) = exp s + ((Fintype.card X:ℝ)-1) := by
  have he (x : X) : exp (if x = plus then s else 0) =
      (if x = plus then exp s - 1 else 0) + 1 := by split <;> simp
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem solid_sum (A : Finset G.E) :
    (∑ σ : G.V → X with G.solid A σ, exp (∑ i, if σ i = plus then b i else 0)) =
      G.clusters (Fintype.card X - 1 : ℝ) b A := by
  rw [solid_image,sum_image]
  · simp only [Function.comp_apply,cluster_bias,Real.exp_sum]
    rw [← Fintype.prod_sum (κ := fun _ : ↥(G.comps A) => X)
      (fun C x => exp (if x = plus then ∑ i ∈ C.val, b i else 0))]
    simp only [color_factor,clusters]
    exact prod_attach (G.comps A) (fun C => exp (∑ i ∈ C, b i) + (Fintype.card X - 1 : ℝ))
  intro σ _ τ _ h
  funext C
  obtain ⟨v,rfl⟩ := G.cluster_onto A C
  exact congrFun h v

theorem marked_potts : G.potts plus b w = G.Z (Fintype.card X - 1 : ℝ) b w := by
  unfold potts Z
  simp_rw [prod_one_add,powerset_univ,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  have he (σ : G.V → X) :
      (∏ e ∈ A, if σ (G.left e) = σ (G.right e) then w e else 0) =
        if G.solid A σ then ∏ e ∈ A, w e else 0 := by
    split
    next h => exact prod_congr rfl (fun e he => ite_eq_left (h e he))
    next h =>
      unfold solid at h
      push Not at h
      obtain ⟨e,he,hh⟩ := h
      exact prod_eq_zero he (ite_eq_right hh)
  simp_rw [he,mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul,solid_sum,mul_comm]
  rfl

end
end Bethe.Graph
