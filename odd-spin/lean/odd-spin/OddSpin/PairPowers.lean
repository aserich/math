module

public import OddSpin.ReplicaKernel
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace OddSpin.Replica
noncomputable section

/-! The secant bounds cost a multiple of the displacement itself,
even arbitrarily close to the one-step space. -/

lemma abs_pow_le {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) : |x^k| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

lemma pow_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (k : ℕ) :
    |x^k-y^k| ≤ k * |x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = |x*(x^k-y^k) + (x-y)*y^k| := by rw [show x^(k+1)-y^(k+1) =
           x*(x^k-y^k)+(x-y)*y^k by ring]
      _ ≤ |x| * |x^k-y^k|+|x-y| * |y^k| := by
        simpa only [abs_mul] using abs_add_le (x*(x^k-y^k)) ((x-y)*y^k)
      _ ≤ 1 * (k * |x-y|) + |x-y| * 1 :=
        add_le_add (mul_le_mul hx ih (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (abs_pow_le hy k) (abs_nonneg _))
      _ = _ := by push_cast; ring

/-- The Frechet remainder on a plateau centered at z.
The proof works on the full signed cube. -/
theorem pow_tangent {x y z δ : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hdx : |x-z| ≤ δ) (hdy : |y-z| ≤ δ) (k : ℕ) :
    |x^(k+1)-y^(k+1)-(k+1:ℝ)*z^k*(x-y)| ≤ (k+1:ℝ)*k*δ*|x-y| := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans hdx
  induction k with
  | zero => simp
  | succ k ih =>
    let r := x^(k+1)-y^(k+1)-(k+1:ℝ)*z^k*(x-y)
    let e := (x-z)*((k+1:ℝ)*z^k)+(y^(k+1)-z^(k+1))
    have he : |e| ≤ 2*(k+1:ℝ)*δ := by
      unfold e
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k+1:ℝ))]
      have h₁ := mul_le_mul hdx (mul_le_mul_of_nonneg_left (abs_pow_le hz k)
        (by positivity : 0 ≤ (k+1:ℝ))) (by positivity) hd
      have h₂ := (pow_lip hy hz (k+1)).trans
        (mul_le_mul_of_nonneg_left hdy (Nat.cast_nonneg _))
      push_cast at h₂
      linarith
    push_cast
    calc
      _ = |x*r + e*(x-y)| := by unfold r e; congr 1; ring
      _ ≤ |x*r|+|e*(x-y)| := abs_add_le _ _
      _ ≤ 1 * ((k+1:ℝ)*k*δ*|x-y|) + (2*(k+1:ℝ)*δ)*|x-y| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hx ih (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      _ = _ := by ring

def plateau (m q t : ℝ) := if m < t then q else 0

theorem pair_secant {q x y δ m t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hq : |q| ≤ 1)
    (hdx : |x-plateau m q t| ≤ δ) (hdy : |y-plateau m q t| ≤ δ)
    {p : ℕ} (hp : 3 ≤ p) :
    |x^(p-1)-y^(p-1)-((p:ℝ)-1)*q^(p-2)*(if m < t then x-y else 0)| ≤
      ((p:ℝ)-1)*(p-2)*δ*|x-y| := by
  have hz : |plateau m q t| ≤ 1 := by unfold plateau; split <;> simp_all
  have h := pow_tangent hx hy hz hdx hdy (p-2)
  rw [show p-2+1=p-1 by omega, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat,
    show (p:ℝ)-2+1=p-1 by ring] at h
  by_cases ht : m < t
  · simpa [plateau,ht] using h
  · simpa [plateau,ht,zero_pow (by omega : p-2 ≠ 0)] using h

lemma blend_close {x y q δ t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : |x-q| ≤ δ) (hy : |y-q| ≤ δ) :
    |y+t*(x-y)-q| ≤ δ := by
  calc
    _ = |(1-t)*(y-q)+t*(x-q)| := by congr 1; ring
    _ ≤ |(1-t)*(y-q)|+|t*(x-q)| := abs_add_le _ _
    _ ≤ (1-t)*δ+t*δ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hx ht.1)
    _ = δ := by ring

end
end OddSpin.Replica
