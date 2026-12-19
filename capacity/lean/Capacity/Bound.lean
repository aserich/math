module

public import Capacity.Series

/-! From the coefficient bounds to an inequality on the complete series. -/

@[expose] public section
namespace Capacity
open Real Set Filter
noncomputable section

/-- Only three properties of the product moments are needed. -/
structure MomentControl (t : ℕ → ℝ) : Prop where
  decreasing : Antitone t
  third : (t 0)^3 ≤ t 2
  sixth : ∀ i, (t i)^6 ≤ t (6*i+5)

variable {a b : ℕ → ℝ} {u v T h : ℝ}

theorem complement (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hu : HasSum (fun i ↦ coeff i * part (a i) (b i)) u) :
    a 0 / 2 ≤ 1 - u := by
  have H := coeff_sum.sub hu
  have h0 := sum_le_hasSum {0} (fun i _ ↦ sub_nonneg.mpr
    (mul_le_of_le_one_right (coeff_pos i).le
      ((part_le (ha i) (hb i)).trans (sub_le_self 1 (ha i).1)))) H
  rw [Finset.sum_singleton] at h0
  linarith only [h0,mul_le_mul_of_nonneg_left (part_le (ha 0) (hb 0)) (coeff_pos 0).le,
    mul_le_mul_of_nonneg_right coeff_zero (ha 0).1]

theorem large_first (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (control : MomentControl (fun i ↦ a i * b i))
    (hu : HasSum (fun i ↦ coeff i * part (a i) (b i)) u)
    (hv : HasSum (fun i ↦ coeff i * part (b i) (a i)) v)
    (hT : HasSum (fun i ↦ coeff i * tc (a i) (b i)) T)
    (hfirst : 4/5 < a 0*b 0) : 17/16 * (u+v) ≤ T := by
  let t := fun i ↦ a i*b i
  let d := fun i ↦ gap (a i) (b i)
  have he : HasSum (fun i ↦ weight i * d i) ((T-17/16*(u+v))*log 2) := by
    refine ((hT.sub ((hu.add hv).mul_left (17/16))).mul_right (log 2)).congr_fun ?_
    intro i
    unfold coeff d gap
    field_simp [log2pos.ne']
  suffices 0 ≤ (T - 17/16*(u+v))*log 2 from
    sub_nonneg.mp (nonneg_of_mul_nonneg_left this log2pos)
  by_cases H : ∃ m, t m < 1/2
  · classical
    let m := Nat.find H
    have hm : t m < 1/2 := Nat.find_spec H
    have start : 3 ≤ m := by
      by_contra! h
      have hh : t 2 ≤ t m := control.decreasing (by omega)
      have th : (t 0)^3 ≤ t 2 := control.third
      have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5)
        (show 4/5 ≤ t 0 from hfirst.le) 3
      linarith
    have before : ∀ i < m, 1/2 ≤ t i := fun i hi ↦ le_of_not_gt (Nat.find_min H hi)
    apply ge_of_tendsto he.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop m] with n hn
    refine sum_gap start hn (fun i hi ↦ good (ha i) (hb i) (before i hi)) ?_
      (fun i ↦ worst (ha i) (hb i))
    intro i hi
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
    apply middle (ha i) (hb i) (before i hr)
    have h6 : t i ^6 ≤ t m := (control.sixth i).trans (control.decreasing (by omega))
    apply (pow_le_pow_iff_left₀ (mul_nonneg (ha i).1 (hb i).1)
        (by norm_num : (0:ℝ) ≤ 9/10) (by decide : 6 ≠ 0)).mp
    change t i ^ 6 ≤ (9/10:ℝ)^6
    linarith
  · apply ge_of_tendsto he.tendsto_sum_nat
    exact Eventually.of_forall (fun n ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (weight_pos i).le (good (ha i) (hb i) (le_of_not_gt (fun h ↦ H ⟨i,h⟩))))

/-- The two-group inequality with the degree correction. -/
theorem parity_series (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (control : MomentControl (fun i ↦ a i * b i))
    (hu : HasSum (fun i ↦ coeff i * part (a i) (b i)) u)
    (hv : HasSum (fun i ↦ coeff i * part (b i) (a i)) v)
    (hT : HasSum (fun i ↦ coeff i * tc (a i) (b i)) T)
    (hh : 0 ≤ h) (hh₁ : h ≤ 17/16*u) (hh₂ : 16/17*(1-u) ≤ 1-h) :
    h + (1-h)*v ≤ T := by
  by_cases H : a 0*b 0 ≤ 4/5
  · have hh' : 16/17 * (a 0/2) ≤ 1-h := by
      linarith only [hh₂,complement ha hb hu]
    have hv' := complement hb ha hv
    have hp := mul_le_mul hh' hv' (by linarith [(hb 0).1]) (by linarith [(ha 0).1])
    have hd : 1 - T ≤ (4/17)*(a 0*b 0) := by
      have hs := coeff_sum.mul_right ((4/17)*(a 0*b 0))
      rw [one_mul] at hs
      refine hasSum_le ?_ (coeff_sum.sub hT) hs
      intro i
      have hanti : a i*b i ≤ a 0*b 0 := control.decreasing (Nat.zero_le _)
      have hi := low (ha i) (hb i) (hanti.trans H)
      have H' := mul_le_mul_of_nonneg_left
        (hi.trans (mul_le_mul_of_nonneg_left hanti (by norm_num : (0:ℝ) ≤ 4/17)))
        (coeff_pos i).le
      linarith only [H']
    linarith only [hp,hd]
  · have hv' : 0 ≤ v := by
      simpa using sum_le_hasSum ∅
        (fun i _ ↦ mul_nonneg (coeff_pos i).le (part_nonneg (hb i) (ha i))) hv
    linarith only [hh₁, hv', mul_nonneg hh hv',
      large_first ha hb control hu hv hT (lt_of_not_ge H)]

end
end Capacity

