module
public import Occupy.Expectation

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def mid (r s : ℕ) := (r:ℝ)*s/(r+s:ℝ)
def loss (r s : ℕ) (x : ℝ) := total r s - entropy r s x

def rowLaw (a b j : ℕ) := (a.choose j:ℝ) * b.choose j / (a+b).choose a
def colLaw (r s m i : ℕ) := (coeff r s m i:ℝ) / ((r+s).choose r:ℝ)^m

def loc (A : Batch r s d) (j : ℕ) := (d:ℝ)*j/A.m
def support (A : Batch r s d) := range (min A.a A.b+1)
def pre (A : Batch r s d) (j : ℕ) :=
  front d j (A.a-j) * front d j (A.b-j) / front d A.a A.b

def W (A : Batch r s d) (j : ℕ) :=
  rowLaw A.a A.b j / rowLaw (d*A.a) (d*A.b) (d*j) * colLaw r s A.m (d*j)

@[simp] theorem in_support : j ∈ support A ↔ j ≤ A.a ∧ j ≤ A.b := by
  simp [support]

theorem loc_nonneg (A : Batch r s d) (j : ℕ) : 0 ≤ loc A j := by unfold loc; positivity
theorem loc_mul (A : Batch r s d) (j : ℕ) : A.m * loc A j = (d:ℝ)*j :=
  mul_div_cancel₀ _ A.mpos.ne'

theorem pre_pos (A : Batch r s d) (j : ℕ) : 0 < pre A j :=
  div_pos (mul_pos (front_pos _ _ _) (front_pos _ _ _)) (front_pos _ _ _)

theorem pre_bound (P : Params r s d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Batch r s d) j, pre A j ≤ B := by
  obtain ⟨u,hu,h⟩ := front_bound P.hd
  refine ⟨u*u*u,by positivity,?_⟩
  intro A j
  rw [pre,div_eq_mul_inv]
  exact mul_le_mul (mul_le_mul (h _ _).1 (h _ _).1 (front_pos _ _ _).le hu.le)
    (h _ _).2 (inv_pos.mpr (front_pos _ _ _)).le (mul_nonneg hu.le hu.le)

theorem rowLaw_pos (h : j ≤ a) (g : j ≤ b) : 0 < rowLaw a b j :=
  div_pos (by exact_mod_cast Nat.mul_pos (Nat.choose_pos h) (Nat.choose_pos g)) (comb_pos _ _)
theorem colLaw_nonneg (r s m i : ℕ) : 0 ≤ colLaw r s m i := by unfold colLaw; positivity
theorem W_nonneg (A : Batch r s d) (j : ℕ) : 0 ≤ W A j := by
  unfold W rowLaw colLaw
  positivity

theorem row_ratio (h : j ≤ a) (d : ℕ) :
    (a.choose j:ℝ) / ((d*a).choose (d*j):ℝ) =
    front d j (a-j)*exp (-((d:ℝ)-1)*total j (a-j:ℝ)) := by
  have hh := front_rule d j (a-j)
  rw [← Nat.mul_add,Nat.add_sub_of_le h,Nat.cast_sub h] at hh
  exact hh

theorem loss_scale (hj : j ∈ support A) :
    (d:ℝ)*(total A.a A.b - entropy A.a A.b j) = A.m * loss r s (loc A j) := by
  have h (a b : ℕ) (ha : j ≤ a) (e : (d:ℝ)*a = A.m*(b:ℝ)) :
      d*total j (a-j:ℝ) = A.m*total (loc A j) (b-loc A j) := by
    have hu : (j:ℝ) ≤ a := by exact_mod_cast ha
    have hv : loc A j ≤ b := by
      apply le_of_mul_le_mul_left _ A.mpos
      rw [loc_mul,← e]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    rw [← total_scale (by positivity) (by positivity) (sub_nonneg.mpr hu),mul_sub,e,
      ← loc_mul A,← mul_sub,total_scale (by positivity) (loc_nonneg A _) (sub_nonneg.mpr hv)]
  obtain ⟨ha,hb⟩ := in_support.mp hj
  rw [loss,entropy,entropy,mul_sub,A.bal_total,mul_add,h _ _ ha A.ones,h _ _ hb A.zeros,
      ← mul_add,← mul_sub]

theorem rowLaw_ratio (P : Params r s d) (hj : j ∈ support A) :
    rowLaw A.a A.b j / rowLaw (d*A.a) (d*A.b) (d*j) =
      pre A j * exp (A.m * (tiltRate d * loss r s (loc A j))) := by
  obtain ⟨ha,hb⟩ := in_support.mp hj
  rw [rowLaw,rowLaw,div_div_div_comm,mul_div_mul_comm,row_ratio ha,row_ratio hb,
    front_rule,pre]
  rw [mul_mul_mul_comm (front d j _) (exp _),mul_div_mul_comm,← exp_add,← exp_sub]
  congr 2
  have hd := P.hd
  rw [tiltRate,mul_left_comm (A.m:ℝ),← loss_scale hj,entropy]
  field_simp
  ring

theorem W_formula (P : Params r s d) (hj : j ∈ support A) :
    W A j = pre A j * exp (A.m * (tiltRate d * loss r s (loc A j))) *
      colLaw r s A.m (d*j) := by rw [W,rowLaw_ratio P hj]

theorem colLaw_le (P : Params r s d) (hm : 0 < m)
    (hi : (i:ℝ)/m ≤ mid r s) :
    colLaw r s m i ≤ exp (-(m:ℝ) * (frac r s * loss r s (i/m))) := by
  have hh := coefficient_bound r s m i P.hr P.hs P.hk hm hi
  have he : ((r+s).choose r:ℝ)^m = exp ((m:ℝ)*(frac r s * total r s)) := by
    rw [← (rate P.hr P.hs P.hk).2.2,exp_nat_mul,exp_log (comb_pos r s)]
  rw [colLaw,he]
  refine (div_le_div_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [← exp_sub,loss]
  congr 1
  ring

theorem W_tail (P : Params r s d) (hj : j ∈ support A) (hx : loc A j ≤ mid r s) :
    W A j ≤ pre A j * exp (-(A.m:ℝ) * ((frac r s - tiltRate d) * loss r s (loc A j))) := by
  have e : (↑(d*j:ℕ):ℝ)/A.m = loc A j := by simp [loc]
  have h := colLaw_le P A.hm (e.trans_le hx)
  rw [e] at h
  rw [W_formula P hj]
  refine (mul_le_mul_of_nonneg_left h (mul_pos (pre_pos _ _) (exp_pos _)).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring
end
end Occupy
