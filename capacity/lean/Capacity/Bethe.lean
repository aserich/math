module

public import Capacity.Sharp

/-!
Here σ already includes the factor M. The subset witnesses are expressed
as the three separate information equalities R,V,U, making the interface
to the fixed-point construction explicit.
-/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

structure FixedData (I : Finset ι) (n k : ι → ℝ) (σ : Finset ι → ℝ)
    (H₀ value : ℝ) where
  μ : ι → Law
  ν : ι → Law
  h : ι → ℝ
  G : ℝ
  hn : ∀ i, 0 < n i
  hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1
  hu : ∀ i, h i ≤ 17/16 * uAfter (μ i) (ν i)
  hc : ∀ i, 16/17*(1-uAfter (μ i) (ν i)) ≤ 1 - h i
  degree : ∀ i, 0 < uAfter (μ i) (ν i) → h i < 17/16 * uAfter (μ i) (ν i)
  entropy : ∀ S : Finset ι, S ⊆ I → G + σ S ≤
      ∑ i ∈ I, (if i ∈ S then n i-k i else n i*vAfter (μ i) (ν i))
  cost : value-H₀ = (∑ i ∈ I, (n i*totalCorrelation (μ i) (ν i) - k i*h i)) - G

variable {I : Finset ι} {n k : ι → ℝ} {σ : Finset ι → ℝ} {H₀ value : ℝ}

theorem FixedData.lower (p : FixedData I n k σ H₀ value) (S₀ : Finset ι)
    (hmin : ∀ S, S ⊆ I → σ S₀ ≤ σ S) :
    H₀ + σ S₀ ≤ value ∧ (value = H₀ + σ S₀ → ∀ i ∈ I,
      moment (p.μ i) 0 * moment (p.ν i) 0 = 0 ∨
      moment (p.μ i) 0 * moment (p.ν i) 0 = 1) := by
  let a := fun i ↦ n i * vAfter (p.μ i) (p.ν i)
  let b := fun i ↦ n i - k i
  let lhs := fun i ↦ (1-p.h i)*a i + p.h i*b i
  let rhs := fun i ↦ n i * totalCorrelation (p.μ i) (p.ν i) - k i*p.h i
  have hc : ∀ S : Finset ι, S ⊆ I →
      p.G + σ S₀ + (if S = ∅ then 0 else (0:ℝ)) ≤
         ∑ i ∈ I, (if i ∈ S then b i else a i) := by
    intro S hS
    simp only [ite_self,add_zero]
    exact (add_le_add_right (hmin S hS) _).trans (p.entropy S hS)
  have hlo : p.G + σ S₀ ≤ ∑ i ∈ I, lhs i := by
    simpa only [zero_mul,add_zero,lhs] using subset_average I a b p.h p.hh _ _ hc
  have hhi : ∀ i ∈ I, lhs i ≤ rhs i := by
    intro i _
    unfold lhs rhs a b
    linarith only [mul_le_mul_of_nonneg_left
      (parity _ _ (p.hh i).1 (p.hu i) (p.hc i)) (p.hn i).le]
  have hcost : value-H₀ = (∑ i ∈ I, rhs i) - p.G := p.cost
  constructor
  · linarith only [hlo, sum_le_sum hhi, hcost]
  · intro hvalue i hi
    have ha := moment_range (p.μ i) 0
    have hb := moment_range (p.ν i) 0
    have ht0 := mul_nonneg ha.1 hb.1
    have ht1 := (mul_le_of_le_one_left hb.1 ha.2).trans hb.2
    rcases ht0.eq_or_lt with h|h
    · exact Or.inl h.symm
    rcases ht1.eq_or_lt with h'|h'
    · exact Or.inr h'
    have hstrict : lhs i < rhs i := by
      unfold lhs rhs a b
      linarith only [mul_lt_mul_of_pos_left
        (strict_parity _ _ (p.hh i).1 (p.hu i) (p.hc i) (p.degree i) h h') (p.hn i)]
    have hsum := sum_lt_sum hhi ⟨i,hi,hstrict⟩
    exfalso
    linarith only [hlo,hsum,hcost,hvalue]

/-- Minimize over all base fixed points. The subset construction gives
one point with the indicated site, check and incidence values for each S.
The missing information is the entropy of U_S given the complement and
the channel, summed over the batch. -/
theorem exact_bethe {P : Type*}
    (I : Finset ι) (n k : ι → ℝ) (σ missing : Finset ι → ℝ)
    (H₀ : ℝ) (R V U : P → ℝ)
    (p : ∀ t, FixedData I n k σ H₀ (R t + V t - U t))
    (chain_rule : ∀ S, S ⊆ I → σ S = (∑ i ∈ S, n i) - missing S - ∑ i ∈ S, k i)
    (witness : ∀ S, S ⊆ I → ∃ t,
      R t = H₀ - (∑ i ∈ S, k i) - missing S ∧
      V t = (∑ i ∈ S, n i) ∧ U t = 0) :
    ∃ S₀, S₀ ⊆ I ∧ (∀ S, S ⊆ I → σ S₀ ≤ σ S) ∧
      IsLeast (Set.range (fun t ↦ R t+V t-U t)) (H₀+σ S₀) ∧
      ∀ t, R t+V t-U t = H₀+σ S₀ → ∀ i ∈ I,
        moment ((p t).μ i) 0 * moment ((p t).ν i) 0 = 0 ∨
        moment ((p t).μ i) 0 * moment ((p t).ν i) 0 = 1 := by
  obtain ⟨S,hS,h⟩ := exists_min_image I.powerset σ (powerset_nonempty I)
  have hsub := mem_powerset.mp hS
  have hmin : ∀ T, T ⊆ I → σ S ≤ σ T := fun T ht ↦ h T (mem_powerset.mpr ht)
  refine ⟨S,hsub,hmin,⟨?_,?_⟩,fun t ↦ ((p t).lower S hmin).2⟩
  · obtain ⟨t,hr,hv,hu⟩ := witness S hsub
    exact ⟨t,by linarith only [hr,hv,hu,chain_rule S hsub]⟩
  · rintro _ ⟨t,rfl⟩
    exact ((p t).lower S hmin).1

end
end Capacity

