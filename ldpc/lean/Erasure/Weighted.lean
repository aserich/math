module
public import Erasure.Join

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}

def rem (x : ℝ) (i : ℕ) := 1 - mon i x

theorem rem_unit (h : |x| ≤ 1) (n : ℕ) : rem x n ∈ Set.Icc (0:ℝ) 1 := by
  have he : mon n x = |x|^(2*(n+1)) := by
    rw [mon,pow_mul,pow_mul,sq_abs]
  exact ⟨sub_nonneg.mpr (by rw [he]; exact pow_le_one₀ (abs_nonneg _) h),
    sub_le_self _ (mon_nn _ _)⟩

theorem rem_mono (h : |x| ≤ 1) : Monotone (rem x) := by
  intro i j hij
  simp only [rem,mon,pow_mul]
  exact sub_le_sub_left (pow_le_pow_of_le_one (sq_nonneg _) (sq_le_one_iff_abs_le_one x |>.mpr h)
    (Nat.succ_le_succ hij)) 1

structure Weight (q : ℕ → ℝ) : Prop where
  unit : ∀ i, q i ∈ Set.Icc (0:ℝ) 1
  mono : Monotone q

theorem Weight.mul (l : Weight q) (r : Weight t) : Weight (fun i => q i*t i) :=
  ⟨fun i => ⟨mul_nonneg (l.unit i).1 (r.unit i).1,
    (mul_le_of_le_one_right (l.unit i).1 (r.unit i).2).trans (l.unit i).2⟩,
    fun i j h => mul_le_mul (l.mono h) (r.mono h) (r.unit i).1 (l.unit j).1⟩

theorem Weight.rem (hx : |x| ≤ 1) : Weight (rem x) := ⟨rem_unit hx,rem_mono hx⟩

theorem Weight.one : Weight fun _ => 1 := ⟨fun _ => ⟨zero_le_one,le_rfl⟩, monotone_const⟩

theorem crossing (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (r : Weight q) : ∃ t : ℝ, ∀ i, q i * delta x y (i+1) ≤ t * delta x y (i+1) := by
  classical
  by_cases hn : ∃ i : ℕ, delta x y (i+1) ≤ 0
  · refine ⟨q (Nat.find hn),fun i => ?_⟩
    rcases lt_or_ge i (Nat.find hn) with hl|hu
    · exact mul_le_mul_of_nonneg_right (r.mono hl.le) (not_le.mp (Nat.find_min hn hl)).le
    apply mul_le_mul_of_nonpos_right (r.mono hu)
    induction i,hu using Nat.le_induction with
    | base => exact Nat.find_spec hn
    | succ i _ ih => exact negative_successor hx h hy (Nat.succ_pos i) ih
  exact ⟨1,fun i => mul_le_mul_of_nonneg_right (r.unit i).2
    (not_le.mp (fun h => hn ⟨i,h⟩)).le⟩

theorem deficit (x y : ℝ) (i : ℕ) :
    (1+y*x)/2 * rem (plus y x) i + (1-y*x)/2 * rem (minus y x) i -
      rem y i * rem x i = delta x y (i+1) := by
  simp only [rem,mon,pow_mul,delta,mul_pow]
  ring

theorem zero_sum (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    HasSum (fun i => coeff i * delta x y (i+1)) 0 := by
  obtain ⟨hl,hu,hm,hM,hp,hP⟩ := ranges hx h hy
  have ha := abs_le.mpr (show -1 ≤ x ∧ x ≤ 1 from ⟨by linarith,h.trans hy⟩)
  have hb := abs_le.mpr (show -1 ≤ y ∧ y ≤ 1 from ⟨by linarith,hy⟩)
  have hc := series (show |x*y| ≤ 1 by rw [abs_of_nonneg hl];exact hu.trans (h.trans hy))
  have hd := series (show |minus y x| ≤ 1 by rw [abs_of_nonneg hm]; exact hM.trans hy)
  have he := series (show |plus y x| ≤ 1 by rw [abs_of_nonneg ((hx.trans h).trans hp)];exact hP)
  have hf := (((series ha).add (series hb)).sub hc).sub
    ((he.mul_left ((1+y*x)/2)).add (hd.mul_left ((1-y*x)/2)))
  rw [balance hb ha,mul_comm x y,add_comm (divFair x),sub_self] at hf
  refine hf.congr_fun fun i => ?_
  simp only [delta,mon,pow_mul,mul_pow]
  ring

theorem tilt_nonpos (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (r : Weight q)
    (hs : HasSum (fun i => coeff i*q i*delta x y (i+1)) a) : a ≤ 0 := by
  obtain ⟨z,hz⟩ := crossing hx h hy r
  have he := (zero_sum hx h hy).mul_left z
  rw [mul_zero] at he
  refine hasSum_le (fun i => ?_) hs he
  linarith only [mul_le_mul_of_nonneg_left (hz i) (coeff_pos i).le]


end
end OnePool.Erasure
