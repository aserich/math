module
public import Erasure.ShortWord

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n u : ℕ} {σ : Matching n 6} {s : Mask n 2}
    {V : Finset (Fin n × Fin 2)} {T : Finset (Fin n)}
open scoped Classical

theorem price_count {x : ℝ} (hx : 0 ≤ x) (h : u ≤ n) :
    (n.choose u:ℝ) * x^u ≤ exp (n*x) := by
  have hh : (x+1)^n ≤ exp (n*x) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _
  rw [add_pow] at hh
  have ht := single_le_sum (f := fun i : ℕ => x^i * (1:ℝ)^(n-i) * (n.choose i:ℝ))
    (s := range (n+1)) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
  exact le_trans (by rw [one_pow,mul_one,mul_comm]) (ht.trans hh)

theorem weighted (h : smallRange n u) :
    let a := (u:ℝ)/n
    let x := √a
    ((n*2).choose u:ℝ) * (n.choose (3*u/2):ℝ) * x^(5*u) ≤ exp 3 ^ u := by
  intro a x
  have hn : 0 < (n:ℝ) := by obtain ⟨_,_⟩ := h;exact_mod_cast (show 0 < n by omega)
  have he : a ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (by have := h.2;omega))
  have hm : 0 ≤ a := by unfold a;positivity
  have hx : 0 ≤ x := sqrt_nonneg _
  have hx' : x ≤ 1 := by exact Real.sqrt_le_one.mpr he
  have hs : x^2 = a := sq_sqrt hm
  have hh := price_count hm (show u ≤ n*2 by have := h.2;omega)
  have ht := price_count hm (show 3*u/2 ≤ n by have := h.2;omega)
  have hz : x^(5*u) ≤ a^u * a^(3*u/2) := by
    rw [← hs,← pow_add,← pow_mul]
    exact pow_le_pow_of_le_one hx hx' (by omega)
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  refine (mul_le_mul hh ht (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_nat_mul]
  congr 1
  unfold a
  push_cast
  field_simp
  ring

def majorant (n u : ℕ) := ((27*exp 3)*√((u:ℝ)/n))^u

theorem short_bound (h : smallRange n u) : chance (possible n u) ≤ majorant n u := by
  let a := (u:ℝ)/n
  let z := √a
  have hs : z^2 = a := Real.sq_sqrt (by unfold a;positivity)
  have he : (3*(u:ℝ)/n)^(3*u) = z^(5*u)*(27*z)^u := by
    rw [pow_mul,pow_mul,← mul_pow, mul_div_assoc]
    have hm : ((3:ℝ)*a)^3 = z^5*(27*z) := by rw [← hs];ring
    exact congrArg (· ^ u) hm
  refine (first_estimate h).trans ?_
  rw [he,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (weighted h) (by unfold z;positivity)).trans_eq ?_
  rw [← mul_pow]
  unfold majorant
  congr 1
  unfold z a
  ring


end
end OnePool.Erasure
