module
public import ModuleSAT.Matrix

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

def Deviates (t ε : ℝ) (Z : Batch G F k n m) := ε ≤ |normalized Z - t|

theorem mgf_choice (ht : 0 ≤ t) (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s*b ≤ 1 ∧ t*(s*b)^2 < s*(ε/2) := by
  let s := min (1/(b+1)) ((ε/2)/(t*b^2+1))
  have hs : 0 < s := by unfold s;positivity
  have hh := (le_div_iff₀ (show 0 < b+1 by positivity)).mp
    (show s ≤ 1/(b+1) from min_le_left _ _)
  have hh' := (le_div_iff₀ (show 0 < t*b^2+1 by positivity)).mp
    (show s ≤ (ε/2)/(t*b^2+1) from min_le_right _ _)
  exact ⟨s,hs,by linarith,by linarith [mul_le_mul_of_nonneg_left hh' hs.le,sq_pos_of_pos hs]⟩

theorem raw_exp (w : Marks G F k) (h : Density M t) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      chance (draws w (n+1) (M n)) (Deviates (best w t 0) ε) ≤ 2 * exp (-c)^(n+1) := by
  let b := log (Nat.card F)
  obtain ⟨s,hs,hsb,hc⟩ := mgf_choice h.nonneg (group_nn F) he
  let c := (s*(ε/2)-t*(s*b)^2)/2
  have hp : 0 < c := by unfold c b;linarith
  have hr := h.next.mul_const ((s*b)^2)
  have hm := ((rank_limit w h).sub_const (best w t 0)).abs
  rw [sub_self,abs_zero] at hm
  refine ⟨c,hp,?_⟩
  filter_upwards [hr.eventually_lt_const (show t*(s*b)^2 < s*(ε/2)-c from by unfold c b;linarith),
    hm.eventually_lt_const (half_pos he)] with n hn hm'
  have hn' : 0 < n+1 := Nat.succ_pos _
  have hn₁ : (0:ℝ) < n+1 := by positivity
  have hm'' := raw_mgf_tail (n := n+1) w (M n) hs hsb ((n+1:ℝ)*(ε/2))
  refine le_trans (chance_mono _ ?_) (hm''.trans ?_)
  · intro Z hZ
    unfold Deviates normalized at hZ
    rw [Nat.cast_succ] at hZ
    have hu := abs_sub_le (rawLog Z/(n+1:ℝ)) (rankMean w (n+1) (M n)/(n+1:ℝ)) (best w t 0)
    rw [← sub_div,abs_div,abs_of_pos hn₁] at hu
    have hv : ε/2 ≤ |rawLog Z-rankMean w (n+1) (M n)|/(n+1:ℝ) := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ hn₁).mp hv
  rw [← Real.exp_nat_mul,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hn₁] at hn
  unfold b at hn
  linarith

theorem raw_summable (w : Marks G F k) (h : Density M t) (he : 0 < ε) :
    Summable (fun n => chance (draws w (n+1) (M n)) (Deviates (best w t 0) ε)) := by
  obtain ⟨c,hc,hu⟩ := raw_exp w h he
  have hs := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (by linarith)))
  apply Summable.of_norm_bounded_eventually_nat (hs.mul_left 2)
  filter_upwards [hu] with n hn
  rwa [Real.norm_eq_abs,abs_of_nonneg (chance_nn _ _)]

theorem raw_limit (w : Marks G F k) (h : Density M t) (he : 0 < ε) :
    Vanishes (fun n => chance (draws w (n+1) (M n)) (Deviates (best w t 0) ε)) :=
  (raw_summable w h he).tendsto_atTop_zero

end
end ModuleSAT

