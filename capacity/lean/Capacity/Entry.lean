module

public import Capacity.Window
public import Capacity.Discrepancy

/-!
Quantitative entry into the low-error region. The half-line is
nonincreasing in information, hence nondecreasing in the scalar Z.
Only positions at or to the right of z are used for the lower bound.
-/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

private theorem triangle (w : ℕ) :
    2 * ∑ j ∈ range w, ((j:ℝ)+1) = w*((w:ℝ)+1) := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rw [sum_range_succ]
    push_cast
    linarith

theorem window_half {w : ℕ} (hw : 0 < w) (z : ℕ) (Z reply : ℕ → ℝ)
    (hZ : ∀ i, 0 ≤ Z i) (hmono : Monotone Z)
    (hcheck : ∀ j ∈ range w,
        ∑ k ∈ range w, Z (z+j-k) ≤ (w:ℝ)*reply (z+j)) :
    Z z / 2 ≤ (∑ j ∈ range w, reply (z+j))/(w:ℝ) := by
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have hl : ∀ j ∈ range w, ((j:ℝ)+1)*Z z ≤ (w:ℝ)*reply (z+j) := by
    intro j hj
    refine le_trans ?_ (hcheck j hj)
    have h : ∑ k ∈ range (j+1), Z z ≤ ∑ k ∈ range (j+1), Z (z+j-k) := by
      apply sum_le_sum
      intro k hk
      have := mem_range.mp hk
      exact hmono (by omega)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_of_lt (mem_range.mp hj))) (fun _ _ _ ↦ hZ _))
  have hs := sum_le_sum hl
  rw [← sum_mul, ← mul_sum] at hs
  apply (le_div_iff₀ hw').mpr
  apply le_of_mul_le_mul_left _ hw'
  have ht := congrArg (fun x : ℝ ↦ x * Z z) (triangle w)
  linarith only [hs, ht, mul_nonneg hw'.le (hZ z)]

/-- A lower bound on full punctured-bit entropy from the reply
parameter. The input inequality is H >= Z(full)^2/2. -/
theorem punctured_bound {d D : ℕ} (hd : d ≤ D) {r h : ℝ}
    (hr : 31⁻¹^2 ≤ r) (hh : (r^d)^2/2 ≤ h) :
    (((31:ℝ)⁻¹)^(4*D))/2 ≤ h := by
  have hi : 0 ≤ (31:ℝ)⁻¹ := by norm_num
  have hpow := pow_le_pow_of_le_one hi (by norm_num) (Nat.mul_le_mul_left 4 hd)
  have he : (((31:ℝ)⁻¹^2)^d)^2 = ((31:ℝ)⁻¹)^(4*d) := by
    rw [← pow_mul, ← pow_mul, show 2*(d*2) = 4*d by omega]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) hr d
  have h2 := pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) d) h1 2
  rw [he] at h2
  linarith only [hh,hpow,h2]

/-- At one of the first T rounds, some index in [L,L+J) cannot have
the lower bound implied by a persistent bad tag. This finite lemma
uses the actual profile shift, including the time residual. -/
theorem entry {E : Type*} [Preorder E] {c : Comparison E}
    {w L J T : ℕ} (hw : 0 < w) (hJ : 0 < J) (hT : 0 < T)
    (p : ℕ → Profile c w) (a b : ℕ → ℕ → ℝ)
    {C γ H₀ : ℝ} (pos : 0 < γ)
    (width : C/w ≤ γ/4) (span : 4*C*w ≤ J*γ/4)
    (rounds : ((L+J:ℕ):ℝ)*C ≤ T*(w*(γ/4)))
    (top : ∀ t, (p t).cost 0 ≤ H₀)
    (bound : ∀ t i, (p t).value 0 - (p t).value i ≤ C)
    (hn : ∀ t i, 0 ≤ (p t).τ i)
    (time : (∑ t ∈ range T, ∑ i ∈ range (L+J), (p t).τ i) ≤ ((L+J:ℕ):ℝ)*C)
    (space : ∀ t, (∑ j ∈ range J, (a t (L+j)+b t (L+j))) ≤ 2*C*w) :
    ∃ t < T, ∃ z, L ≤ z ∧ z < L+J ∧
        (p t).cost z - H₀ < γ - 2*(a t z+b t z) := by
  have h : (∑ t ∈ range T, ∑ i ∈ range (L+J), (p t).τ i) ≤
      ∑ _t ∈ range T, w*(γ/4) := by
    simpa using time.trans rounds
  obtain ⟨t,ht,ht'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hT.ne') h
  have hk : (∑ j ∈ range J, 2*(a t (L+j)+b t (L+j))) ≤ ∑ _j ∈ range J, γ/4 := by
    rw [← mul_sum, sum_const,card_range,nsmul_eq_mul]
    linarith only [space t,span]
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hJ.ne') hk
  have hle : L+j < L+J := Nat.add_lt_add_left (mem_range.mp hj) L
  refine ⟨t,mem_range.mp ht,L+j,by omega,hle,?_⟩
  have hτ : (∑ i ∈ range (L+j), (p t).τ i) ≤ w*(γ/4) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hle.le) (fun i _ _ ↦ hn t i)) ht'
  have he := (p t).prefix_bound hw (L+j) (top t) (bound t (L+j))
  have htau' : (∑ i ∈ range (L+j), (p t).τ i) / w ≤ γ/4 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hw : (0:ℝ) < w), mul_comm]
    exact hτ
  linarith only [pos,width,hj',htau',he]

end
end Capacity

