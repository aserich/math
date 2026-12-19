module

public import OddSpin.HjDisorder

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {N : ℕ} {b : ℝ}

/-- The Gaussian in the exponent, with the factor √2 included. -/
def noiseAt (b : ℝ) (s : Spins N) (w : Disorder N) : ℝ :=
  dot (common b s.1) w.1 + ∑ j, dot (column b s.1) (w.2 j) * fresh s.1 s.2 j

def thirdR (s t : Spins N) := innerSum (fresh s.1 s.2) (fresh t.1 t.2)/(N:ℝ)
def covarianceAt (b : ℝ) (s t : Spins N) :=
  variancePart b (pairX b s.1 t.1) (pairY b s.1 t.1) +
    b*pairX b s.1 t.1*thirdR s t

/-- Scalar product of the Gaussian coefficient vectors in the exponent. -/
def gramAt (b : ℝ) (s t : Spins N) :=
  dot (common b s.1) (common b t.1) +
    ∑ j, dot (fun i => column b s.1 i * fresh s.1 s.2 j)
             (fun i => column b t.1 i * fresh t.1 t.2 j)

theorem gramAt_eq (hb : Small b) (hN : 0 < N) (s t : Spins N) :
    gramAt b s t = 2*N*covarianceAt b s t := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have h (x y : ℝ) : dot (fun i => column b s.1 i*x) (fun i => column b t.1 i*y) =
      (2*b*pairX b s.1 t.1) * (x*y) := by
    rw [←column_inner hb hN]
    unfold dot
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
  rw [gramAt,common_inner hb hN,covarianceAt,thirdR,innerSum]
  simp_rw [h]
  rw [← Finset.mul_sum]
  field_simp

theorem thirdR_self (hb : Small b) (hN : 0 < N) (a : Pattern N) (s : Choice a) :
    thirdR ⟨a,s⟩ ⟨a,s⟩ = 1-occupied b (xOf b a) (vOf b a) := by
  change (∑ i, fresh a s i * fresh a s i)/(N:ℝ) = _
  rw [fresh_sum a s (fresh a s)]
  have he (j : Fin (nFree a)) : fresh a s (loc a j) * phase (s j) = 1 := by
    rw [fresh_loc]
    unfold phase;split <;> norm_num
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [relation hb hN, mul_div_cancel_left₀ _ hn.ne']

def logPrior (b : ℝ) (s : Spins N) :=
  N*((2+b^2)*xOf b s.1+2*vOf b s.1-log 2)

def mass (b : ℝ) (s : Spins N) (w : Disorder N) :=
  exp (logPrior b s + noiseAt b s w - N*covarianceAt b s s)

def freeEnergy (N : ℕ) (b : ℝ) :=
  priorLog b-(∫ w, log (∑ s : Spins N, mass b s w) ∂disorder N)/(N:ℝ)

theorem factor_mass (hb : Small b) (hN : 0 < N) (a : Pattern N)
    (s : Choice a) (w : Disorder N) :
    mass b ⟨a,s⟩ w =
    exp (N*score b (xOf b a) (vOf b a) + dot (common b a) w.1) *
      ∏ j, (exp (dot (column b a) (w.2 (loc a j))*phase (s j))/2) := by
  rw [mass,Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum,show (2:ℝ)^nFree a = exp ((nFree a:ℝ)*log 2) by
      rw [exp_nat_mul,exp_log (by norm_num)],←exp_sub,←exp_add, relation hb hN]
  unfold noiseAt covarianceAt logPrior score
  rw [thirdR_self hb hN]
  simp only [fresh_sum, self_X,self_Y]
  congr 1
  ring

end
end OddSpin.HJ

