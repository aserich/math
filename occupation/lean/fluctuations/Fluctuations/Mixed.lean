module
public import Fluctuations.Density

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

variable {μ : Measure Paths} [IsProbabilityMeasure μ]

def tilt (d k h : ℕ) (u : Fin L → ℝ) (ω : Paths) :=
  exp (-(∑ i, u i * means d k h L i)) *
    ∏ i : Fin L, (1+u i) ^ takeFirst L ω i

def extend (k h L : ℕ) (i : Fin (L+1)) : ℝ :=
  Fin.lastCases (0:ℝ) (fun j => signal k (h+j.val+1)) i

theorem extend_eq (d k h L : ℕ) (ω : Paths) :
    tilt d k h (extend k h L) ω = part d k h L ω := by
  simp only [tilt, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,extend,
    Fin.lastCases_last, Fin.lastCases_castSucc,zero_mul,add_zero,one_pow,mul_one]
  rfl

theorem extend_nn (hk : 3 ≤ k) (h L : ℕ) (i : Fin (L+1)) : 0 ≤ 1 + extend k h L i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extend]
  · simp only [extend, Fin.lastCases_castSucc]
    exact (signal_pos hk (Nat.succ_pos _)).le

theorem mixed (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k) (u v : Fin L → ℝ)
    (hu : ∀ i, 0 ≤ 1+u i) (hv : ∀ i, 0 ≤ 1+v i) :
    Integrable (fun ω => tilt d k h u ω * tilt d k h v ω) μ ∧
    (∫ ω, tilt d k h u ω * tilt d k h v ω ∂μ) =
      exp (∑ i, u i * v i * means d k h L i) := by
  let c := -(∑ i, u i * means d k h L i) + -(∑ i, v i * means d k h L i)
  have he (ω : Paths) : tilt d k h u ω * tilt d k h v ω =
      exp c * ∏ i, ((1+u i) * (1+v i)) ^ (takeFirst L ω i) := by
    simp only [tilt,c,exp_add,mul_pow,prod_mul_distrib]
    ring
  simp_rw [he]
  have hr := finite_mean hμ hd hk _ (fun i => mul_nonneg (hu i) (hv i)) c
  refine ⟨hr.1, hr.2.trans ?_⟩
  unfold c
  rw [← sum_neg_distrib,← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
  exact congrArg exp (sum_congr rfl fun i _ => by ring)

theorem adjacent (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k) (L : ℕ) :
    Integrable (fun ω => part d k h (L+1) ω * part d k h L ω) μ ∧
    (∫ ω, part d k h (L+1) ω * part d k h L ω ∂μ) = norm2 d k h L := by
  have hc := mixed hμ hd hk (fun i : Fin (L+1) => signal k (h+i.val+1))
    (extend k h L) (fun _ => (signal_pos hk (Nat.succ_pos _)).le) (extend_nn hk h L)
  simp_rw [extend_eq] at hc
  refine ⟨hc.1,hc.2.trans ?_⟩
  simp only [norm2,cost,Fin.sum_univ_castSucc,extend,Fin.lastCases_castSucc,
    Fin.lastCases_last,mul_zero,zero_mul,add_zero,sq]
  rfl

theorem difference (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k) (L : ℕ) :
    Integrable (fun ω => (part d k h (L+1) ω - part d k h L ω)^2) μ ∧
    (∫ ω, (part d k h (L+1) ω - part d k h L ω)^2 ∂μ) = norm2 d k h (L+1) - norm2 d k h L := by
  have h₁ := square_part hμ hd hk (L+1)
  have h₂ := square_part hμ hd hk L
  have ha := adjacent hμ hd hk L
  simp_rw [sub_sq, mul_assoc (2:ℝ)]
  have he := ha.1.const_mul 2
  refine ⟨(h₁.1.sub he).add h₂.1,?_⟩
  rw [integral_add (show Integrable (fun ω => (part d k h (L+1) ω)^2 -
        2*(part d k h (L+1) ω * part d k h L ω)) μ from h₁.1.sub he) h₂.1,integral_sub h₁.1 he,integral_const_mul,
    h₁.2,h₂.2,ha.2]
  ring

end
end Occupy.Product
