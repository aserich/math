module
public import ModuleSAT.StopBound

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {Z Z' : Batch G F k n m} {M' N' D' : ℕ → ℕ} {H J : AddSubgroup F}

theorem series_half (m : ℕ) :
    ∑ i ∈ range m, (i+1:ℝ)*(1/2:ℝ)^i ≤ 4 := by
  suffices ∑ i ∈ range m, (i+1:ℝ)*(1/2:ℝ)^i =
      4 - (2*m+4:ℝ)*(1/2:ℝ)^m by
    rw [this];exact sub_le_self _ (by positivity)
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ,ih,pow_succ,Nat.cast_succ];ring

def stopRadius (k : ℕ) (t : ℝ) :=
  min (1 / (k:ℝ)) (((1/2) / stopFactor k t)^2)

theorem radius_pos (hk : 3 ≤ k) (t : ℝ) : 0 < stopRadius k t := by
  have := stop_factor_pos hk t
  have : 0 < k := by omega
  unfold stopRadius;positivity

theorem summand [NeZero n] (w : Marks G F k) (hk : 3 ≤ k)
    (hm : (m:ℝ) ≤ t * n) (hu : (j+1:ℝ) ≤ stopRadius k t * n) :
    chance (draws w n m) (SmallSet (j+1)) ≤
      stopFactor k t * √(1/(n:ℝ)) * ((j+1:ℝ)*(1/2:ℝ)^j) := by
  have hn := NeZero.pos n
  have hp := stop_factor_pos hk t
  have he := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr hu
  unfold stopRadius at he
  have ha := he.trans (min_le_left _ _)
  have hc : k * (j+1) ≤ n := by
    have hh := (div_le_div_iff₀ (by positivity) (show (0:ℝ) < k by exact_mod_cast
      (show 0 < k by omega))).mp ha
    rw [one_mul,mul_comm] at hh
    exact_mod_cast hh
  have hb : stopFactor k t * √((j+1:ℝ)/n) ≤ 1/2 := by
    rw [mul_comm,← le_div_iff₀ hp,Real.sqrt_le_left (by positivity)]
    exact he.trans (min_le_right _ _)
  have hs : √((j+1:ℝ)/n) ≤ √(1/(n:ℝ)) * (j+1:ℝ) := by
    rw [show (j+1:ℝ)/n = 1/(n:ℝ) * (j+1) by ring,Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  refine (stop_bound w hk hm hc).trans ?_
  rw [Nat.cast_succ,pow_succ',← mul_assoc, mul_assoc (stopFactor k t) (√(1/(n:ℝ)))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hp.le)
    (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)

def sparseGraph (δ : ℝ) (Z : Batch G F k n m) :=
  FewStops (fun e => (Z e).2) ⌈δ * n⌉₊

theorem rare_stops [NeZero n] (w : Marks G F k) (hk : 3 ≤ k) (hm : (m:ℝ) ≤ t * n) :
    chance (draws w n m) (fun Z => ¬ sparseGraph (stopRadius k t) Z) ≤
      stopFactor k t * √(1/(n:ℝ)) * 4 := by
  let r := ⌈stopRadius k t * n⌉₊
  refine le_trans (chance_boole _ (range (r-1)) (fun i => SmallSet (i+1)) ?_) ?_
  · intro Z hZ
    unfold sparseGraph FewStops at hZ
    push Not at hZ
    obtain ⟨S,hS,he,hc⟩ := hZ
    have hp := card_pos.mpr hS
    exact ⟨S.card-1,mem_range.mpr (by unfold r;omega),S,by omega,he⟩
  have hp := stop_factor_pos hk t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (series_half (r-1)) (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  apply summand w hk hm
  rw [← Nat.cast_one,← Nat.cast_add]
  exact (Nat.lt_ceil.mp (show i + 1 < r by have := mem_range.mp hi;omega)).le

theorem stop_limit (w : Marks G F k) (hk : 3 ≤ k) (h : Density M' s) (ht : s < t) :
    Vanishes (fun n => chance (draws w (n+1) (M' n)) (fun Z => ¬ sparseGraph (stopRadius k t) Z)) := by
  have hv := ((show Tendsto _ _ _ from qn_vanish).sqrt.const_mul (stopFactor k t)).mul_const 4
  simp only [Real.sqrt_zero,mul_zero,zero_mul] at hv
  apply Vanishes.bound hv
  filter_upwards [h.next.eventually_lt_const ht] with n hn
  rw [abs_of_nonneg (chance_nn _ _)]
  rw [← Nat.cast_succ,div_lt_iff₀ (by positivity)] at hn
  simpa only [qn,Nat.cast_succ] using rare_stops w hk hn.le

end
end ModuleSAT

