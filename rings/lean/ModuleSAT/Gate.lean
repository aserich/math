module
public import ModuleSAT.Distinct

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

variable {φ : ∀ n : ℕ, Batch G F k (n+1) (M n) → ℝ}

theorem gate_bound (w : Marks G F k) (h : Density M t)
    (hφ : ∀ n Z, 0 ≤ φ n Z) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      (experiment w (n+1) (M n)).E (φ n) ≤ b * (draws w (n+1) (M n)).E (φ n) := by
  let c := exp (-(t*k^2))/2
  have hc : 0 < c := half_pos (Real.exp_pos _)
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [gate_limit w h (half_lt_self (Real.exp_pos _))] with n hn
  rw [simple_gate w _ hn.1,← div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
  exact (mul_le_mul_of_nonneg_right hn.2.le (Dist.nonneg _ (hφ n))).trans
    (given_le (hc.trans hn.2) (hφ n))

theorem gate_zero (w : Marks G F k) (h : Density M t)
    (hφ : ∀ n Z, 0 ≤ φ n Z)
    (he : Vanishes (fun n => (draws w (n+1) (M n)).E (φ n))) :
    Vanishes (fun n => (experiment w (n+1) (M n)).E (φ n)) := by
  obtain ⟨b,_,hb⟩ := gate_bound w h hφ
  exact squeeze_zero' (Eventually.of_forall fun _ => Dist.nonneg _ (hφ _)) hb (he.left _)

theorem gate_one (w : Marks G F k) (h : Density M t)
    (hφ : ∀ n Z, φ n Z ≤ 1) (he : Tendsto (fun n => (draws w (n+1) (M n)).E (φ n)) atTop (𝓝 1)) :
    Tendsto (fun n => (experiment w (n+1) (M n)).E (φ n)) atTop (𝓝 1) := by
  have hh := gate_zero w h (φ := fun n Z => 1 - φ n Z) (fun n Z => sub_nonneg.mpr (hφ n Z))
    (by simpa only [Vanishes,Dist.sub,Dist.const,sub_self] using he.const_sub 1)
  simp only [Vanishes,Dist.sub,Dist.const] at hh
  simpa only [sub_sub_cancel,sub_zero] using hh.const_sub 1

theorem experiment_summable (w : Marks G F k) (h : Density M t) (he : 0 < ε) :
    Summable (fun n => chance (experiment w (n+1) (M n)) (Deviates (best w t 0) ε)) := by
  obtain ⟨b,_,hb⟩ := gate_bound w h (φ := fun _ Z => mask (Deviates (best w t 0) ε Z))
    (fun _ _ => mask_nn _)
  apply Summable.of_norm_bounded_eventually_nat ((raw_summable w h he).mul_left b)
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (chance_nn _ _)]
  exact hn

theorem experiment_limit (w : Marks G F k) (h : Density M t) (he : 0 < ε) :
    Vanishes (fun n => chance (experiment w (n+1) (M n)) (Deviates (best w t 0) ε)) :=
  (experiment_summable w h he).tendsto_atTop_zero

omit [Finite F] in
theorem norm_bounds (Z : Batch G F k n m) :
    normalized Z ∈ Set.Icc (0:ℝ) (log (Nat.card G)) := by
  have hp := group_nn G
  unfold normalized rawLog
  exact ⟨div_nonneg (hsize_nonneg _) (by positivity),
    div_le_of_le_mul₀ (by positivity) hp (by rw [mul_comm];exact config_le _)⟩

theorem experiment_l1 (w : Marks G F k) (h : Density M t) :
    Vanishes (fun n => (experiment w (n+1) (M n)).E fun Z =>
      |normalized Z - best w t 0|) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n =>
    ha.trans_le (Dist.nonneg _ fun _ => abs_nonneg _)),?_⟩
  intro b hb
  let B := log (Nat.card G) + |best w t 0|
  have hh := (experiment_limit w h (half_pos hb)).right B
  unfold Vanishes at hh
  filter_upwards [hh.eventually_lt_const (half_pos hb)] with n hn
  let p := experiment w (n+1) (M n)
  have he (Z : Batch G F k (n+1) (M n)) : |normalized Z - best w t 0| ≤
      b/2 + mask (Deviates (best w t 0) (b/2) Z) * B := by
    by_cases hz : Deviates (best w t 0) (b/2) Z
    · rw [keep hz,one_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (norm_bounds Z).1]
      exact le_add_of_nonneg_of_le (half_pos hb).le (add_le_add (norm_bounds Z).2 le_rfl)
    rw [drop hz,zero_mul,add_zero]
    exact (lt_of_not_ge hz).le
  apply lt_of_le_of_lt (p.mono he)
  rw [Dist.add,Dist.const,Dist.right]
  unfold chance at hn
  unfold p
  linarith

end
end ModuleSAT

