module

public import OddSpin.HjEquation

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {K : ℕ} [NeZero K] {b t d u v w : ℝ} {φ : Four → ℝ}

omit [NeZero K] in
lemma vary_avg (q : Diags K) (j : Fin K) (a i : Fin 3) (y : ℝ) :
    avgK (vary q j a y) i = avgK q i + if i=a then y/(K:ℝ) else 0 := by
  by_cases h : i=a
  · simp [avgK,vary,h,Finset.sum_add_distrib,add_div]
  · simp [avgK,vary,h]

def reduceK (b : ℝ) (p : ℝ × Diags K) : Four :=
  (p.1,rho b*avgK p.2 0,rho b*avgK p.2 1,finalK p.2)

lemma reduce_cts (p : ℝ × Diags K) :
    ContDiffAt ℝ 2 (reduceK (K:=K) b) p := by
  unfold reduceK finalK avgK
  fun_prop

theorem reduced_gradient (q : Diags K)
    (hx : HasDerivAt (fun x => φ (t,x,rho b*avgK q 1,finalK q)) u (rho b*avgK q 0))
    (hy : HasDerivAt (fun y => φ (t,rho b*avgK q 0,y,finalK q)) v (rho b*avgK q 1))
    (hz : HasDerivAt (fun z => φ (t,rho b*avgK q 0,rho b*avgK q 1,z)) w (finalK q)) :
    gradientAt (φ ∘ reduceK b) t q (vector b u v w) := by
  intro j a
  have hh (i : Fin 3) := ((((hasDerivAt_id' (0:ℝ)).div_const (K:ℝ)).const_add
    (avgK q i)).const_mul (rho b))
  have hk : (K:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  fin_cases a
  · have h := hx.comp_of_eq 0 (hh 0) (by simp)
    simpa [Function.comp_def,reduceK,vary_avg,finalK,vary,vector,mul_left_comm,mul_comm,
      mul_assoc,div_eq_mul_inv] using h
  · have h := hy.comp_of_eq 0 (hh 1) (by simp)
    simpa [Function.comp_def,reduceK,vary_avg,finalK,vary,vector,mul_left_comm,mul_comm,
      mul_assoc,div_eq_mul_inv] using h
  · by_cases he : j = lastK K
    · subst j
      have h := hz.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add (finalK q)) (by simp)
      simpa [Function.comp_def,reduceK,vary_avg,finalK,vary,vector,mul_div_cancel_left₀ _ hk]
        using h
    · simpa [Function.comp_def,reduceK,vary_avg,finalK,vary,vector,he,Ne.symm he]
        using hasDerivAt_const (0:ℝ) (φ (t,rho b*avgK q 0,rho b*avgK q 1,finalK q))

end
end OddSpin.HJ

