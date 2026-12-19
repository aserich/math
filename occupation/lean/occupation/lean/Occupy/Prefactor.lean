module
public import Occupy.Homogeneous

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

/-- Division by the leading exponential in n!, including n=0. -/
def scaled (n : ℕ) := (n.factorial:ℝ) * exp (n - n*log n)

def ratioD (d n : ℕ) : ℝ := scaled (d*n) / scaled n

def front (d a b : ℕ) : ℝ := ratioD d a * ratioD d b / ratioD d (a+b)

theorem scaled_pos (n : ℕ) : 0 < scaled n := by
  have hn := Nat.factorial_pos n
  unfold scaled
  positivity

theorem ratioD_pos (d n : ℕ) : 0 < ratioD d n :=
  div_pos (scaled_pos _) (scaled_pos _)

theorem front_pos (d a b : ℕ) : 0 < front d a b :=
  div_pos (mul_pos (ratioD_pos _ _) (ratioD_pos _ _)) (ratioD_pos _ _)

theorem comb_pos (a b : ℕ) : 0 < ((a+b).choose a:ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : a ≤ a+b)

theorem scaled_add (a b : ℕ) :
    scaled (a+b) = ((a+b).choose a:ℝ) * scaled a * scaled b / exp (total a b) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← Nat.choose_symm_add] at h
  have f := congrArg (Nat.cast (R := ℝ)) h
  push_cast at f
  simp only [scaled,Nat.cast_add,← f,total]
  rw [show (a:ℝ)+b-((a:ℝ)+b)*log ((a:ℝ)+b) =
      (a-a*log a)+(b-b*log b)-(((a:ℝ)+b)*log ((a:ℝ)+b)-a*log a-b*log b) by ring,
      exp_sub,exp_add]
  ring

/-- All boundary effects, including empty cells, are in front. -/
theorem front_rule (d a b : ℕ) :
    ((a+b).choose a:ℝ) / ((d*a + d*b).choose (d*a):ℝ) =
      front d a b * exp (-((d:ℝ)-1)*total a b) := by
  unfold front ratioD
  rw [Nat.mul_add,scaled_add (d*a),scaled_add a,Nat.cast_mul,Nat.cast_mul,
    total_scale (by positivity) (by positivity) (by positivity),
    show -((d:ℝ)-1)*total a b = total a b - d*total a b by ring,exp_sub]
  have h1 := comb_pos a b
  have h2 := comb_pos (d*a) (d*b)
  have h3 := scaled_pos a
  have h4 := scaled_pos b
  have h5 := scaled_pos (d*a)
  have h6 := scaled_pos (d*b)
  field_simp
end
end Occupy
