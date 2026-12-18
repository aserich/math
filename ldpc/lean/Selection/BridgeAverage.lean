module
public import Selection.Exchange

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}
variable {ε z r d opt : ℝ} {Ψ : Statistic Q} {N : ℕ}

theorem av_sqrt {S : Type} [Fintype S] (μ : Trial S)
    {g : Dist S → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    av μ (fun x => √(g x)) ≤ √(av μ g) := by
  apply Real.le_sqrt_of_sq_le
  have he (x) : √(g x) ^ 2 = g x := sq_sqrt (hn x)
  exact (av_jensen_sq μ hg.sqrt).trans_eq (congrArg (av μ) (funext he))

theorem gramError_nn (k : ℕ) (b d : ℝ) (ht : 0 ≤ T) (hr : 0 ≤ r) :
    0 ≤ gramError k b T d r := by unfold gramError;positivity

theorem bridgeBound_nn (k : ℕ) (b B d : ℝ) (ht : 0 ≤ T) (hr : 0 ≤ r) :
    0 ≤ bridgeBound k b B T d r :=
  mul_nonneg (by norm_num) (mul_nonneg (replicaCap_pos _ _).le (gramError_nn _ _ _ ht hr))

theorem avg_bridge (ρ : Trial Q) {g : Dist Q → ℝ} (hg : Continuous g)
    (hn : ∀ x, 0 ≤ g x) (hD : av ρ g ≤ D)
    (k : ℕ) (b B r : ℝ) (ht : 0 ≤ T) :
    av ρ (fun q => bridgeBound k b B T (g q) r) ≤ bridgeBound k b B T D r := by
  have hu : Continuous fun x => b^2 * g x := continuous_const.mul hg
  have hv : Continuous fun x => T * (k * √(b^2 * g x)) :=
    continuous_const.mul (continuous_const.mul hu.sqrt)
  unfold bridgeBound gramError
  rw [av_left,av_left,av_add ρ hv continuous_const,av_const,av_left,av_left]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ht) le_rfl)
    (replicaCap_pos _ _).le) (by norm_num)
  refine (av_sqrt ρ hu (fun x => mul_nonneg (sq_nonneg _) (hn x))).trans ?_
  rw [av_left]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD (sq_nonneg _))

def bridgeRoot [NeZero n] (W : Config Q k → ℝ) (b B T r : ℝ) (q : Dist (Config Q n)) :=
  √(bridgeBound k b B T (fluct W q) r)

theorem bridgeRoot_ct [NeZero n] (W : Config Q k → ℝ) (b B T r : ℝ) :
    Continuous (bridgeRoot (n := n) W b B T r) :=
  (continuous_const.mul (continuous_const.mul
    ((continuous_const.mul (continuous_const.mul
      (continuous_const.mul (fluct_ct W)).sqrt)).add continuous_const))).sqrt

theorem WeakDep.bridgeRoot_le [NeZero n] (h : WeakDep ρ δ) (H : Window W a b)
    (B : ℝ) (ht : 0 ≤ T) (hr : 0 ≤ r) :
    av ρ (bridgeRoot W b B T r) ≤
      √(bridgeBound k b B T (fluctBound Q k b δ) r) := by
  have hc : Continuous fun q : Dist (Config Q n) => bridgeBound k b B T (fluct W q) r :=
    continuous_const.mul (continuous_const.mul
      ((continuous_const.mul (continuous_const.mul
        (continuous_const.mul (fluct_ct W)).sqrt)).add continuous_const))
  exact (av_sqrt ρ hc (fun _ => bridgeBound_nn _ _ _ _ ht hr)).trans
    (sqrt_le_sqrt (avg_bridge ρ (fluct_ct W) (fluct_nn W) (h.fluctuation H) _ _ _ _ ht))

def rootBound (Q : Type) [Fintype Q] (k : ℕ) (b B T h : ℝ) (n : ℕ) :=
  √(bridgeBound k b B T (fluctBound Q k b (depError Q h n)) (repeats k T n))

theorem rootBound_small (Q : Type) [Fintype Q] (hk : 1 ≤ k) (b B T h : ℝ) :
    Tendsto (rootBound Q k b B T h) atTop (𝓝 0) := by
  have hd := fluct_small Q k b h
  have hr := repeats_limit hk T
  have hx := ((((hd.const_mul (b^2)).sqrt.const_mul (k:ℝ)).const_mul T).add
    (hr.const_mul (b^2))).const_mul (replicaCap b B)
  simpa only [mul_zero,Real.sqrt_zero,add_zero] using! (hx.const_mul 2).sqrt

end
end Selection

