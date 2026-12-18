module
public import Selection.Lower

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {k n : ℕ} {T : ℝ}

def ratio (n : ℕ) := (n:ℝ) / (n+1)
def earlier (k : ℕ) (T : ℝ) (n : ℕ) := T * ratio n ^ (k-1)
def correction (k : ℕ) (T : ℝ) (n : ℕ) := n * (T - earlier k T n)
def repeats (k : ℕ) (T : ℝ) (n : ℕ) :=
  correction k T n + T - k * earlier k T n

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity
theorem ratio_le (n : ℕ) : ratio n ≤ 1 :=
  (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)

theorem earlier_mem (k n : ℕ) (ht : 0 ≤ T) : earlier k T n ∈ Set.Icc (0:ℝ) T :=
  ⟨mul_nonneg ht (pow_nonneg (ratio_nonneg n) _),
    mul_le_of_le_one_right ht (pow_le_one₀ (ratio_nonneg n) (ratio_le n))⟩

theorem correction_nn (k n : ℕ) (ht : 0 ≤ T) : 0 ≤ correction k T n :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (earlier_mem _ _ ht).2)

theorem ratio_eq (n : ℕ) : ratio n = 1 - 1 / (n+1:ℝ) := by
  rw [ratio]
  field_simp
  ring

theorem ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  simpa only [sub_zero,← ratio_eq] using
    (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)

theorem earlier_limit (k : ℕ) (T : ℝ) : Tendsto (earlier k T) atTop (𝓝 T) := by
  simpa only [one_pow,mul_one] using! (ratio_limit.pow (k-1)).const_mul T

theorem correction_eq (k n : ℕ) (T : ℝ) :
    correction k T n = T * ratio n * ∑ i ∈ range (k-1), ratio n ^ i := by
  have hx : (n:ℝ) * (1-ratio n) = ratio n := by
    conv_lhs => rw [ratio_eq,sub_sub_cancel]
    simp [ratio,div_eq_mul_inv]
  have hg := mul_geom_sum (ratio n) (k-1)
  rw [correction,earlier]
  calc
    _ = T * ((n:ℝ) * (1-ratio n)) * ∑ i ∈ range (k-1), ratio n ^ i := by
      linear_combination (n:ℝ)*T * hg
    _ = _ := by rw [hx]

theorem correction_limit (hk : 1 ≤ k) (T : ℝ) :
    Tendsto (correction k T) atTop (𝓝 (((k:ℝ)-1)*T)) := by
  have hh := ((ratio_limit.const_mul T).mul
    (tendsto_finsetSum (f := fun i n => ratio n ^ i) (a := fun i => (1:ℝ)^i)
      (range (k-1)) fun i _ => ratio_limit.pow i))
  have he : correction k T = fun n => T * ratio n * ∑ i ∈ range (k-1), ratio n ^ i :=
    funext fun n => correction_eq _ n _
  rw [he,mul_comm]
  simpa [Nat.cast_sub hk] using hh

theorem repeats_limit (hk : 1 ≤ k) (T : ℝ) :
    Tendsto (repeats k T) atTop (𝓝 0) := by
  have h := ((correction_limit hk T).add_const T).sub ((earlier_limit k T).const_mul (k:ℝ))
  rw [show ((k:ℝ)-1)*T+T-k*T=0 by ring] at h
  exact h

theorem earlier_scale (hk : 1 ≤ k) (n : ℕ) [NeZero n] (T : ℝ) :
    earlier k T n / (n:ℝ)^k = ((n:ℝ)+1)*T / ((n:ℝ)+1)^k / n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [earlier,ratio,Nat.succ_sub_one,div_pow,pow_succ,pow_succ]
  have hn := cast_pos n
  field_simp

end
end Selection

