module
public import Robustness.Octahedron

@[expose] public section
namespace RowLP.Separation
open MultiView.Many Finset
noncomputable section

/-- Index the row permutations from the second, third and fourth views. -/
def permAt (j : Fin 6) : I → I := match j with
  | 0 => ![0,1,2]
  | 1 => ![0,2,1]
  | 2 => ![1,0,2]
  | 3 => ![1,2,0]
  | 4 => ![2,0,1]
  | 5 => ![2,1,0]

def rowOrders : Fin 6 ≃ Equiv.Perm I :=
  let f (k : Fin 6) := Equiv.ofBijective (permAt k)
    (Finite.injective_iff_bijective.mp fun i j =>
      (by decide : ∀ a i j, permAt a i = permAt a j → i = j) k i j)
  Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_perm];rfl⟩
    intro i j h
    exact (by decide : ∀ i j, permAt i 0 = permAt j 0 → permAt i 1 = permAt j 1 → i = j)
      i j (congrArg (fun σ : Equiv.Perm I => σ 0) h) (congrArg (fun σ : Equiv.Perm I => σ 1) h))

def matching (q : Fin 6 × Fin 6 × Fin 6) (i : I) :=
  four i (permAt q.1 i) (permAt q.2.1 i) (permAt q.2.2 i)

def matchScore (q : Fin 6 × Fin 6 × Fin 6) :=
  ∑ i, tally (matching q i)

def chi (e : RowChoice) := ∑ t, count t e

def histogram (r c : ℕ) :=
  ∑ i : I, ∑ j : I, ∑ s : I, ∑ t : I,
    if (tally (four i j s t),chi (four i j s t)) = (r,c) then 1 else 0

set_option maxHeartbeats 3000000 in
theorem triangles_table :
    [histogram 2 2,histogram 3 2,histogram 4 0,histogram 4 2,histogram 5 2,histogram 6 4] =
      [12,12,3,24,24,6] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem count_maxima :
    Fintype.card (Fin 6 × Fin 6 × Fin 6) = 216 ∧
    (∑ q : Fin 6 × Fin 6 × Fin 6, if matchScore q = 16 then 1 else 0) = 15 := by
  simp only [Fintype.sum_prod_type]
  decide


def labelOrder (q : Fin 6 × Fin 6 × Fin 6) : Orders V I :=
  ![Equiv.refl _,rowOrders q.1,rowOrders q.2.1,rowOrders q.2.2]

theorem normalized_orders {σ : Orders V I} (hs : σ 0 = Equiv.refl _) :
    ∃! q, labelOrder q = σ := by
  refine ⟨(rowOrders.symm (σ 1),rowOrders.symm (σ 2),rowOrders.symm (σ 3)),?_,?_⟩
  · funext i
    fin_cases i <;> simp [labelOrder,hs]
  · rintro ⟨a,b,c⟩ h
    have h₁ : rowOrders a = σ 1 := congrFun h 1
    have h₂ : rowOrders b = σ 2 := congrFun h 2
    have h₃ : rowOrders c = σ 3 := congrFun h 3
    rw [← h₁,← h₂,← h₃]
    simp

theorem matching_value (q : Fin 6 × Fin 6 × Fin 6) :
    value (weight W) (plan (inverse (labelOrder q)) (truth 0)) = (matchScore q:ℝ) := by
  rw [← value_inv (labelOrder q),plan_inverse,value,eval_truth]
  have h (i : I) : reindex (labelOrder q) (MultiView.Many.diag i) = matching q i := by
    funext j
    fin_cases j <;> rfl
  unfold plan matchScore
  simp_rw [h,pair_sum]
  exact_mod_cast rfl

