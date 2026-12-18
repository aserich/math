module
public import Cycles.Locality

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable (G : Graph) (q : ℕ) (w : ℝ)

/-- Potts partition function with equal-color multiplier 1+w. -/
def potts := ∑ σ : G.V → Fin q, ∏ e : G.E,
  (1 + if σ (G.left e) = σ (G.right e) then w else 0)

def solid (A : Finset G.E) (σ : G.V → Fin q) :=
  ∀ e ∈ A, σ (G.left e) = σ (G.right e)

def cluster (A : Finset G.E) (v : G.V) : ↥(G.comps A) :=
  ⟨G.comp A v,mem_image_of_mem _ (mem_univ v)⟩

theorem cluster_onto (A : Finset G.E) : Function.Surjective (G.cluster A) := by
  intro c
  obtain ⟨v,_,hv⟩ := mem_image.mp c.property
  exact ⟨v,Subtype.ext hv⟩

theorem solid_image (A : Finset G.E) :
    univ.filter (G.solid q A) = univ.image (fun σ : ↥(G.comps A) → Fin q => σ ∘ G.cluster A) := by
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

theorem solid_count (A : Finset G.E) : (univ.filter (G.solid q A)).card = q ^ G.k A := by
  rw [solid_image,card_image_of_injective]
  · simp [k]
  intro a b hab
  funext C
  obtain ⟨v,rfl⟩ := G.cluster_onto A C
  exact congrFun hab v

theorem potts_expansion : G.potts q w = G.Z q w := by
  unfold potts Z
  simp_rw [prod_one_add,powerset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  have he (σ : G.V → Fin q) :
      (∏ e ∈ A, if σ (G.left e) = σ (G.right e) then w else 0) =
        if G.solid q A σ then w ^ A.card else 0 := by
    split
    next h => exact (prod_congr rfl (fun e he => ite_eq_left (h e he))).trans (prod_const w)
    next h =>
      unfold solid at h
      push Not at h
      obtain ⟨e,he,hh⟩ := h
      exact prod_eq_zero he (ite_eq_right hh)
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,solid_count,Nat.cast_pow]

theorem potts_locality {Gs : ℕ → Graph} {μ : Law}
    (h : Sofic Gs μ) (hq : 1 < q) (hw : 0 ≤ w) :
    Tendsto (fun j => log ((Gs j).potts q w) / (Gs j).n) atTop (𝓝 (pressure μ q w)) := by
  simp_rw [potts_expansion]
  exact h.limit (by exact_mod_cast hq) hw

end
end Cycles.Graph
