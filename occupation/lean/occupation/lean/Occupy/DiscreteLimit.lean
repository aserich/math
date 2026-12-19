module
public import Occupy.CoefficientsPGF

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {A X : Type} {W : A → Type} {l : Filter A}
variable {p : X → ℝ} {S : ∀ a, Finset (W a)} {T : ∀ a, W a → X}
variable {f g : X → ℝ} {b : ℝ}

open scoped Classical

theorem Pass.bounded [DecidableEq X] (hp : ∀ x, 0 ≤ p x) (h1 : HasSum p 1) (hf : ∀ x, |f x| ≤ b)
    (hS : ∀ᶠ a in l, (S a).Nonempty)
    (h : ∀ y, Pass l S T p (fun x => if x = y then 1 else 0)) :
    Pass l S T p f := by
  refine Pass.approx hp h1 hf ?_
  intro ε hε
  have ht := (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop : Filter (Finset X)))).sub
    (show Tendsto (fun u : Finset X => ∑ i ∈ u, p i) atTop (𝓝 1) from h1)
  have he := ht.mul_const b
  rw [sub_self,zero_mul] at he
  obtain ⟨R,hR⟩ := (he.eventually (gt_mem_nhds hε)).exists
  have hu := Pass.sum R (fun y x => if x = y then 1 else 0) (fun y _ => h y)
  have hv := Pass.sum R (fun y x => (if x = y then 1 else 0) * f y) (fun y _ => (h y).scale _)
  have hr := ((Pass.one hS T h1).sub hu).scale b
  refine ⟨_,_,hv,hr,?_,?_⟩
  · have hh : HasSum (fun x => p x * ∑ y ∈ R, (if x = y then 1 else 0 : ℝ))
        (∑ i ∈ R, p i) := by
      simp only [mul_sum]
      exact hasSum_sum (f:=fun i j => p j * if j = i then 1 else 0)
        fun i _ => (hasSum_ite_eq i (p i)).congr_fun fun j => by
          by_cases h : j = i <;> simp [h]
    rw [← (((h1.sub hh).mul_right b).congr_fun
      (g:=fun x => p x * ((1 - ∑ y ∈ R, (if x=y then 1 else 0)) * b))
      (fun x => by ring)).tsum_eq] at hR
    exact hR
  intro x
  by_cases hx : x ∈ R <;> simp [hx,ite_mul,hf]

variable {I : Type} [Fintype I] [DecidableEq I]

def partialTest (J : Finset I) (y : I → ℕ) (t : I → ℝ) (x : I → ℕ) (i : I) : ℝ :=
  if i ∈ J then (if x i = y i then 1 else 0) else t i ^ x i

omit [Fintype I] in
theorem partial_bound {J : Finset I} {x y : I → ℕ} {t : I → ℝ}
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (K : Finset I) :
    |∏ i ∈ K, partialTest J y t x i| ≤ 1 := by
  rw [abs_prod,← prod_const_one (s:=K) (M:=ℝ)]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  unfold partialTest
  split_ifs
  · simp
  · simp
  rw [abs_pow,abs_of_nonneg (ht _).1]
  exact pow_le_one₀ (ht _).1 (ht _).2

theorem poisson_from_pgf {T : ∀ a, W a → I → ℕ} {a : I → ℝ}
    (hS : ∀ᶠ n in l, (S n).Nonempty) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) →
      Tendsto (fun n => av (S n) (fun w => ∏ i, t i ^ T n w i)) l
        (𝓝 (exp (∑ i, (t i-1)*a i)))) (F : (I → ℕ) → ℝ) (hf : ∀ x, |F x| ≤ b) :
    Pass l S T (independent a) F := by
  have hp (x) : 0 ≤ independent a x := prod_nonneg fun i _ => poisson_nn (ha i) _
  have h1 := independent_total ha
  refine Pass.bounded hp h1 hf hS ?_
  intro y
  have aux (J : Finset I) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
      Pass l S T (independent a) (fun x => ∏ i, partialTest J y t x i) := by
    induction J using Finset.induction_on generalizing t with
    | empty =>
      simp only [partialTest,notMem_empty,ite_false]
      exact ⟨_,independent_test ha (fun i => (ht i).1),h t ht⟩
    | @insert i J hi ih =>
      let g := fun x => ∏ j ∈ univ.erase i, partialTest J y t x j
      have hh : (fun x => ∏ j, partialTest (insert i J) y t x j) =
          fun x => g x * if x i = y i then 1 else 0 := by
        funext x
        rw [← prod_erase_mul _ _ (mem_univ i)]
        congr 1
        · exact prod_congr rfl fun j hj => by simp [partialTest,(mem_erase.mp hj).1]
        simp [partialTest]
      rw [hh]
      refine Pass.coefficient hS hp h1 (fun x => x i) g (fun x => partial_bound ht _) ?_ _
      intro u hu hv
      let v := Function.update t i u
      have hg : ∀ j, 0 ≤ v j ∧ v j ≤ 1 := by
        intro j
        by_cases hj : j = i
        · simp [v,hj,hu,hv]
        simp [v,hj,ht j]
      have he : (fun x => g x * u ^ x i) = fun x => ∏ j, partialTest J y v x j := by
        funext x
        rw [← prod_erase_mul _ _ (mem_univ i)]
        congr 1
        · exact prod_congr rfl fun j hj => by simp [partialTest,v,(mem_erase.mp hj).1]
        simp [partialTest,v,hi]
      rw [he]
      exact ih v hg
  have H := aux univ (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp [partialTest,prod_boole] at H
  simpa only [← funext_iff] using! H
end
end Occupy
