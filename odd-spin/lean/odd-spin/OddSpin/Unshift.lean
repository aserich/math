module
public import OddSpin.PoissonPath

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
namespace OddSpin.Join
noncomputable section
variable {F G : Counts → ℝ} {B : ℝ} {r s : Rates} {d e : ℝ≥0} {p : Counts}


/-! # Recovering a discrepancy at small rates
A quantitative inverse bound for convolution on bounded functions.
The constant depends on the total rate; it is independent of the mesh. -/
variable {C : ℝ}

lemma cancel_bd (hf : ∀ n, |F n| ≤ B)
    (hr : (r.1:ℝ)+(r.2:ℝ) ≤ 1/4) (hz : ∀ n, |shift r F n| ≤ C) :
    ∀ n, |F n| ≤ 2*C := by
  let M := ⨆ n, |F n|
  have hu : ∀ n, |F n| ≤ M := le_ciSup (f:=fun n => |F n|) ⟨B,by rintro _ ⟨n,rfl⟩; exact hf n⟩
  have h₀ := (abs_nonneg _).trans (hu 0)
  have h : M ≤ C + M/2 := by
    apply ciSup_le
    intro n
    have hh := (shift_close hu r n).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))
    linarith [abs_sub_abs_le_abs_sub (F n) (shift r F n),hz n,
      abs_sub_comm (F n) (shift r F n)]
  exact fun n => (hu n).trans (by linarith)

lemma cancel_multi (hf : ∀ n, |F n| ≤ B) (k : ℕ) (hr : (r.1:ℝ)+(r.2:ℝ) ≤ 1/4)
    (hz : ∀ n, |shift (k • r) F n| ≤ C) :
    ∀ n, |F n| ≤ (2:ℝ)^(k+1)*C := by
  induction k generalizing C with
  | zero =>
    rw [zero_smul] at hz
    simpa using cancel_bd hf (by simp : ((((0:Rates).1):ℝ)+((0:Rates).2:ℝ)) ≤ 1/4) hz
  | succ k ih =>
    rw [succ_nsmul',shift_add hf] at hz
    simpa only [pow_succ,mul_assoc] using ih (cancel_bd (shift_bound hf _) hr hz)

def invCost (r : Rates) := (2:ℝ)^(⌊4*((r.1:ℝ)+r.2)⌋₊+1+1)

lemma unshift (hf : ∀ n, |F n| ≤ B) (r : Rates)
    (hz : ∀ n, |shift r F n| ≤ C) : ∀ n, |F n| ≤ invCost r*C := by
  let k := ⌊4*((r.1:ℝ)+r.2)⌋₊+1
  have hk : 4*((r.1:ℝ)+r.2) < k := by
    simpa [k] using Nat.lt_floor_add_one (4*((r.1:ℝ)+r.2))
  have hp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  let s : Rates := (r.1/k,r.2/k)
  have hs : (s.1:ℝ)+(s.2:ℝ) ≤ 1/4 := by
    simp only [s, NNReal.coe_div, NNReal.coe_natCast]
    rw [← add_div, div_le_iff₀ hp]
    linarith
  have he : k • s = r := by
    ext <;> simp only [s, Prod.smul_fst, Prod.smul_snd, NNReal.coe_nsmul,
      NNReal.coe_div, NNReal.coe_natCast] <;> rw [nsmul_eq_mul] <;> field_simp
  rw [← he] at hz
  exact cancel_multi hf k hs hz

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : Counts → E}

omit [CompleteSpace E] in
lemma Joining.jump_size (h : Joining F R C) (hb : ∀ n, |diff F n| ≤ 2) (n : Counts) :
    ‖R (n+right)-R (n+left)‖ ≤ 2 := by
  have hx := (abs_le.mp (hb (n+left+n))).2
  have hy := (abs_le.mp (hb (n+right+n))).1
  have h₁ : diff F (n+left+n) - diff F (n+right+n) =
      ‖R (n+right)-R (n+left)‖^2 := by
    simp only [diff, add_assoc (n+left) n,add_assoc (n+right) n,h.identity,
      norm_sub_sq_real,real_inner_self_eq_norm_sq, real_inner_comm (R (n+left)) (R (n+right))]
    ring
  nlinarith

lemma Joining.control (h : Joining F R C) (hb : ∀ n, |diff F n| ≤ 2)
    (r s t : Rates) (n : Counts) :
    |shift s (diff F) n - shift t (diff F) n| ≤
      invCost r * (2*‖features R (r+s)-features R (r+t)‖) := by
  refine unshift (F:=fun n => shift s (diff F) n-shift t (diff F) n) (B:=4)
    (fun i => by linarith [abs_sub (shift s (diff F) i) (shift t (diff F) i),
      shift_bound hb s i,shift_bound hb t i]) r ?_ n
  intro i
  rw [shift_sub (shift_bound hb s) (shift_bound hb t), ←shift_add hb, ←shift_add hb]
  dsimp only
  rw [h.shift_diff,h.shift_diff,sub_sub_sub_cancel_left,←inner_sub_right,norm_sub_rev]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right
    (h.jump_size hb i) (norm_nonneg _))


end
end OddSpin.Join
