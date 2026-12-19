module
public import Occupy.Simple

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
abbrev Graph (n m : ℕ) := Fin n → Fin m → Bool
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}
variable {e : Ports n d ≃ Ports m k} {G : Graph n m}
open scoped Classical

def adj (e : Ports n d ≃ Ports m k) : Graph n m :=
  fun i j => decide (∃ x, toNode e i x = j)

def flipG (G : Graph n m) : Graph m n := fun i j => G j i

def graphs (n m d k : ℕ) := univ.filter (fun G : Graph n m =>
  (∀ i, pop (G i) true = d) ∧ (∀ j, pop (flipG G j) true = k))

@[simp] theorem in_graphs : G ∈ graphs n m d k ↔
    (∀ i, pop (G i) true = d) ∧ (∀ j, pop (flipG G j) true = k) := by
  rw [graphs,mem_filter,and_iff_right (mem_univ _)]

theorem adj_iff (i : Fin n) (j : Fin m) :
    adj e i j = true ↔ ∃ x, toNode e i x = j := by simp [adj]

theorem reverse_adj (e : Ports n d ≃ Ports m k) : adj e.symm = flipG (adj e) := by
  funext j i
  apply Bool.eq_iff_iff.mpr
  rw [adj_iff,flipG,adj_iff]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨(e.symm (j,y)).2,?_⟩
    unfold toNode at *
    rw [← h,Prod.mk.eta,Equiv.apply_symm_apply]
  · rintro ⟨x,h⟩
    refine ⟨(e (i,x)).2,?_⟩
    unfold toNode at *
    rw [← h,Prod.mk.eta,Equiv.symm_apply_apply]

abbrev Orders (G : Graph n m) (d : ℕ) := ∀ i, Fin d ≃ {j // G i j = true}

def orderOf (h : Simple e) (hg : adj e = G) : Orders G d := by
  intro i
  refine Equiv.ofBijective (fun x => ⟨toNode e i x,by rw [← hg,adj_iff]; exact ⟨x,rfl⟩⟩) ?_
  constructor
  · exact fun _ _ he => h i (congrArg Subtype.val he)
  · rintro ⟨j,hu⟩
    rw [← hg,adj_iff] at hu
    obtain ⟨x,hx⟩ := hu
    exact ⟨x,Subtype.ext hx⟩

theorem orderOf_apply (h : Simple e) (hg : adj e = G) (i : Fin n) (x : Fin d) :
    (orderOf h hg i x).val = toNode e i x := rfl

theorem Simple.degree (h : Simple e) (i : Fin n) : pop (adj e i) true = d := by
  rw [← pop_fiber,← Fintype.card_congr (orderOf h rfl i),Fintype.card_fin]

theorem Simple.graph (h : Simple e) : adj e ∈ graphs n m d k :=
  in_graphs.mpr ⟨h.degree,by rw [← reverse_adj]; exact h.reverse.degree⟩

theorem orders_card (hg : ∀ i, pop (G i) true = d) :
    Fintype.card (Orders G d) = d.factorial^n := by
  have he (i) : Fintype.card (Fin d ≃ {j // G i j = true}) = d.factorial := by
    let u : Fin d ≃ {j // G i j = true} :=
      Fintype.equivOfCardEq (by rw [pop_fiber,hg,Fintype.card_fin])
    rw [Fintype.card_equiv u,Fintype.card_fin]
  rw [Fintype.card_pi]
  simp [he]
end
end Occupy
