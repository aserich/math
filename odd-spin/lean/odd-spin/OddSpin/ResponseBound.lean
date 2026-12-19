module
public import OddSpin.ResponseSeries

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Uniform bound of the linear response remainder -/

open Set Moment
variable {ms : List ℝ} {a b : ℝ} {k : ℕ} {v : Shape → ℝ} {W : Box forest}

lemma size_nn (a : ℝ) (w : Box forest) : 0 ≤ size a w := Real.sqrt_nonneg _

lemma term_rms (x y z : Spin ms) (hm : Allowed ms) (ha : Tiny a) (hk : 0<k)
    (hv : Test v) (i : ℕ) :
    |(a^2)^i * pairU k v (term x y z k i)| ≤
      2^k*64 * (rms (law k) v * size a (vec z - vec y)) * (128*a)^i := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a^2)^i)]
  have hp := ha.1
  have hu := rms_slot_le ha.open ((vec_cube z).sub (vec_cube y)) i
  have hr := rms_nn (law k) v
  refine (mul_le_mul_of_nonneg_left (term_norm x y z hm hk i hv) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cap_degree k i) (mul_nonneg hr (rms_nn ..)))
    (by positivity : 0 ≤ (a^2)^i)).trans ?_
  rw [show (128:ℝ) = 64*2 by norm_num,mul_pow,mul_pow (64:ℝ),← pow_mul,mul_comm 2 i,pow_mul]
  convert mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ a^i*(2^k*64*64^i)*rms (law k) v) using 1 <;> ring

lemma scaled_rms (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (hv : Test v) :
    |pairU k v (scaled x y z a k)| ≤
      2^k*128 * (rms (law k) v * size a (vec z - vec y)) := by
  have hh := geometric_bd (scaled_pairing x y z hm ha hk hv)
    (mul_nonneg (by positivity) (mul_nonneg (rms_nn ..) (size_nn ..)))
    (mul_nonneg (by norm_num) ha.1.le) ha.half (term_rms x y z hm.ok ha hk hv)
  exact hh.trans_eq (by ring)

lemma scaled_rms_tail (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (hv : Test v) :
    |pairU k v (scaled x y z a k) - pairU k v (term x y z k 0)| ≤
      2^k*16384*a * (rms (law k) v * size a (vec z - vec y)) := by
  have hh := geometric_tail (scaled_pairing x y z hm ha hk hv)
    (mul_nonneg (by positivity) (mul_nonneg (rms_nn ..) (size_nn ..)))
    (mul_nonneg (by norm_num) ha.1.le) ha.half (term_rms x y z hm.ok ha hk hv)
  rw [pow_zero,one_mul] at hh
  exact hh.trans_eq (by ring)

def slotChange (x y z : Spin ms) (a : ℝ) (v : Box forest) (i : ℕ) :=
  Moment.weight a i * pairU (degree i) (Tree.raw v (degree i)) (scaled x y z a (degree i))

def jointChange (x y z : Spin ms) (a : ℝ) (v : Box forest) :=
  ∑' i, slotChange x y z a v i

lemma slot_bd (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hw : Bdd W b) (i : ℕ) :
    |slotChange x y z a W i| ≤ 512 * (size a W * size a (vec z-vec y)) * (8*a)^i := by
  have hp := ha.1
  have h := scaled_rms x y z hm ha (k:=degree i) (by unfold degree; omega) (raw_test hw (degree i))
  have hw' : Moment.weight a i ≤ (a^2)^i := div_le_self (by positivity) (by simp)
  rw [slotChange,abs_mul,abs_of_nonneg (weight_nonneg ..)]
  refine (mul_le_mul hw' h (abs_nonneg _) (by positivity)).trans ?_
  rw [show (2:ℝ)^degree i = (2^2:ℝ)^(i+1) from pow_mul ..,pow_succ (2^2:ℝ),show (8:ℝ)=2^2*2 by norm_num,
    mul_pow,mul_pow (2^2:ℝ),← pow_mul,mul_comm 2 i,pow_mul]
  have hl := size_nn a (vec z-vec y)
  convert mul_le_mul_of_nonneg_left (rms_slot_le ha.open hw i)
    (by positivity : 0 ≤ a^i*(2^2:ℝ)^i * 512 * size a (vec z-vec y)) using 1 <;>
    ring

lemma slot_sum (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hw : Bdd W b) :
    Summable (slotChange x y z a W) := by
  have hp := ha.1
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity : 0 ≤ 8*a)
    (by linarith [ha.2])).mul_left _) (fun i => (Real.norm_eq_abs _).trans_le (slot_bd x y z hm ha hw i))

theorem mixed_estimate (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hw : Bdd W b) :
    |jointChange x y z a W - pairU 2 (Tree.raw W 2) (term x y z 2 0)| ≤
      73728 * a * size a (vec z-vec y) * size a W := by
  have hp := ha.1
  have h₁ := geometric_tail (slot_sum x y z hm ha hw).hasSum
    (mul_nonneg (by norm_num) (mul_nonneg (size_nn ..) (size_nn ..)))
    (by positivity : 0 ≤ 8*a) (by linarith [ha.2]) (slot_bd x y z hm ha hw)
  change |jointChange x y z a W - slotChange x y z a W 0| ≤ _ at h₁
  rw [slotChange,show Moment.weight a 0 = 1 by simp [Moment.weight],one_mul] at h₁
  have h₂ := scaled_rms_tail x y z hm ha (k:=2) (by decide) (raw_test hw 2)
  have h₃ : rms (law 2) (Tree.raw W 2) ≤ size a W := by
    simpa [degree] using rms_slot_le ha.open hw 0
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₄ := size_nn a (vec z-vec y)
  change _ + 2^2*16384*a*(rms (law 2) (Tree.raw W 2)*_) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg hp.le h₄)]


end
end OddSpin.Layer
