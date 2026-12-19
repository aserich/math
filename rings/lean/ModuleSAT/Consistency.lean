module
public import ModuleSAT.Vanish

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

theorem enough (h : Density M t) (k : ℕ) :
    ∀ᶠ n in atTop, 0 < n ∧ k ≤ n+1 ∧ M n * qn n ≤ t+1 := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop k,
    h.q.eventually_lt_const (show t < t+1 by linarith)] with n hn hk he
  exact ⟨hn,by omega,he.le⟩

theorem view_change (w : Marks G F k) (h : Density M t) (hd : Thin D)
    (hf : Tame f a) :
    Vanishes (fun n => view w (n+1) (M n) (D n) f - view w n (M n) (D n) f) := by
  apply (test_vanish G k h hd a (t+1)).bound
  filter_upwards [enough h k] with n hn
  let : NeZero n := ⟨hn.1.ne'⟩
  exact cavity_stable w hn.2.1 hf _ _ hn.2.2

theorem root_predict (w : Marks G F k) (h : Density M t) (hd : Thin D)
    (hf : Tame f a) (S : AddSubgroup G) :
    Vanishes (fun n =>
      view w (n+1) (M n) (D n) (fun μ => f μ * alive S μ) -
      view w n (M n) (D n) (fun μ => f μ * predict w t S μ)) := by
  apply ((test_vanish G k h hd a (t+1)).add ((approx_vanish k h).left a)).bound
  filter_upwards [enough h k] with n hn
  let : NeZero n := ⟨hn.1.ne'⟩
  refine (abs_sub_le _ _ _).trans (add_le_add (cavity_test w hn.2.1 hf _ _ S hn.2.2) ?_)
  rw [view_eq,view_eq,← Dist.sub]
  apply Dist.abs_bound
  intro L
  rw [transfer,← mul_sub,abs_mul]
  exact mul_le_mul (hf.size _) (predict_bound w h.nonneg S hn.2.1 _ _) (abs_nonneg _) hf.nn

def difference (w : Marks G F k) (t : ℝ) (S : AddSubgroup G) (μ : Law G) :=
  alive S μ - predict w t S μ

def residual (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  ∑ S, difference w t S μ ^ 2

theorem difference_test (w : Marks G F k) (h : Density M t) (hd : Thin D)
    (hf : Tame f a) (S : AddSubgroup G) :
    Vanishes (fun n =>
      view w n (M n) (D n) (fun μ => f μ * difference w t S μ)) := by
  refine ((root_predict w h hd hf S).sub (view_change w h hd (hf.mul (alive_tame S)))).congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  simp only [view_eq,difference,mul_sub,Dist.sub]
  ring

theorem residual_limit (w : Marks G F k) (h : Density M t) (hd : Thin D) :
    Vanishes (fun n => view w n (M n) (D n) (residual w t)) := by
  have he (S : AddSubgroup G) : Tendsto (fun n =>
      view w n (M n) (D n) (fun μ => difference w t S μ ^ 2)) atTop (𝓝 0) := by
    have hh := difference_test w h hd
      ((alive_tame S).sub (predict_tame w h.nonneg S)) S
    simp only [Vanishes,difference,sq] at hh ⊢
    exact hh
  have hu := tendsto_finsetSum univ (fun S _ => he S)
  rw [sum_const_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  simp only [view_eq,residual,Dist.sum]

theorem residual_nn (w : Marks G F k) (t : ℝ) (μ : Law G) : 0 ≤ residual w t μ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem residual_ct (w : Marks G F k) (t : ℝ) : Continuous (residual w t) := by
  refine continuous_finsetSum _ fun S _ => Continuous.pow ?_ _
  exact ((Dist.E_ct (above S)).sub
    (Real.continuous_exp.comp (((charge_ct (inbox_ct w) (continuous_const (y := hit S))).const_mul t).neg)))

theorem residual_fixed (ht : 0 ≤ t) (he : residual w t μ = 0) : update w t 0 μ = μ := by
  apply upper_ext
  intro S
  have hh : difference w t S μ ^ 2 ≤ 0 :=
    (single_le_sum (f := fun S => difference w t S μ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ S)).trans_eq he
  have hz := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  rw [difference,predict_eq w ht] at hz
  exact (sub_eq_zero.mp hz).symm

end
end ModuleSAT

