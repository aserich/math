module
public import OddSpin.TimeReduction

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Moment
noncomputable section

/-! # L¹ estimates with the pair coordinate exposed

The tail is measured in an auxiliary norm independent of a.
This keeps the constants uniform under time changes. -/

variable {H : Space} {x y z w : Box H} {s r a : ℝ}

def high (x y : Box H) := ∑' i : ℕ, (1/4:ℝ)^i * distAt x y (i+1)

lemma dist_ge (x y : Box H) (i : ℕ) : 0 ≤ distAt x y i :=
  integral_nonneg fun _ => abs_nonneg _
lemma high_ge (x y : Box H) : 0 ≤ high x y :=
  tsum_nonneg fun i => mul_nonneg (by positivity) (dist_ge _ _ _)

lemma dist_bound (hx : Bdd x r) (hy : Bdd y s) (i : ℕ) : distAt x y i ≤ r+s :=
  (le_abs_self _).trans (Replica.avg_bdd (ν:=(axis H i).law)
    (fun t => (abs_abs _).trans_le ((hx.sub hy).bd i t)))

lemma high_sum (hx : Bdd x r) (hy : Bdd y s) :
    Summable fun i : ℕ => (1/4:ℝ)^i * distAt x y (i+1) :=
  .of_nonneg_of_le (fun i => mul_nonneg (by positivity) (dist_ge _ _ _))
    (fun i => mul_le_mul_of_nonneg_left (dist_bound hx hy _) (by positivity))
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right _)

lemma high_bound (hx : Cube x) (hy : Cube y) : high x y ≤ 3 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right (1+1)
  refine ((high_sum hx hy).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (dist_bound hx hy _) (by positivity)) hs).trans ?_
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma dist_power (hx : Cube x) (hy : Cube y) (k i : ℕ) :
    distAt (x^k) (y^k) i ≤ k * distAt x y i := by
  unfold distAt
  rw [← integral_const_mul]
  exact integral_mono (((hx.pow k).int i).sub ((hy.pow k).int i)).abs
    ((((hx.int i).sub (hy.int i)).abs).const_mul _) fun t =>
      Replica.pow_lip (hx.bd i t) (hy.bd i t) k

lemma high_power (hx : Cube x) (hy : Cube y) (k : ℕ) :
    high (x^k) (y^k) ≤ k * high x y := by
  unfold high
  rw [← tsum_mul_left]
  apply (high_sum (hx.pow k) (hy.pow k)).tsum_le_tsum _ ((high_sum hx hy).mul_left _)
  intro i
  rw [mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (dist_power hx hy _ _) (by positivity)

def Small (a : ℝ) := a ∈ Ioc (0:ℝ) (1/2)
lemma Small.unit (h : Small a) : a ∈ Ioo (0:ℝ) 1 :=
  ⟨h.1,h.2.trans_lt (by norm_num)⟩

lemma Small.weight_le (h : Small a) (i : ℕ) : weight a (i+1) ≤ a^2*(1/4:ℝ)^i := by
  have h' := h.2
  have h₀ := h.1
  unfold weight
  apply (div_le_self (by positivity) (by simp; positivity)).trans
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _) (sq_nonneg a)

def rest (a : ℝ) (x y : Box H) := dot a x y - slotProd x y 0

lemma rest_eq (ha : Small a) (hx : Bdd x r) (hy : Bdd y s) :
    rest a x y = ∑' i, weight a (i+1)*slotProd x y (i+1) := by
  rw [rest,dot,(dot_sum ha.unit hx hy).tsum_eq_zero_add,weight_zero,one_mul,add_sub_cancel_left]

lemma slot_mul (hx : Bdd x r) (hy : Bdd y s) {b : ℝ} (hz : Bdd z b) (i : ℕ) :
    |slotProd (x-y) z i| ≤ distAt x y i * b := by
  have hv := hx.sub hy
  rw [slotProd,distAt,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hv.prod hz).int i).abs ((hv.int i).abs.mul_const _) fun t => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz.bd i t) (abs_nonneg _)

lemma rest_diff (ha : Small a) (hx : Bdd x r) (hy : Bdd y s) {b : ℝ} (hz : Bdd z b) :
    |rest a (x-y) z| ≤ a^2*high x y * b := by
  have hs := ((high_sum hx hy).mul_left (a^2)).mul_right b
  rw [rest_eq ha (hx.sub hy) hz,high,← tsum_mul_left,← tsum_mul_right,← Real.norm_eq_abs]
  have hi := (summable_nat_add_iff 1).mpr (dot_sum ha.unit (hx.sub hy) hz)
  refine (norm_tsum_le_tsum_norm hi.norm).trans (hi.norm.tsum_le_tsum (fun i => ?_) hs)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
  rw [← mul_assoc, mul_assoc _ (distAt _ _ _)]
  exact mul_le_mul (ha.weight_le i) (slot_mul hx hy hz _) (abs_nonneg _) (by positivity)

lemma rest_sub (ha : Small a) (hx : Bdd x r) (hy : Bdd y s) {b : ℝ} (hz : Bdd z b) :
    rest a (x-y) z = rest a x z - rest a y z := by
  have h := integral_sub ((hx.prod hz).int 0) ((hy.prod hz).int 0)
  simp only [Pi.mul_apply] at h
  simp only [rest,dot_sub ha.unit hx hy hz,slotProd,Pi.sub_apply,sub_mul,h]
  ring

lemma rest_comm (a : ℝ) (x y : Box H) : rest a x y = rest a y x := by
  rw [rest,rest,dot_comm]
  simp only [slotProd,mul_comm (x _ _) (y _ _)]

lemma rest_lip (ha : Small a) (hx : Cube x) (hy : Cube y) (hz : Cube z) (hw : Cube w) :
    |rest a x z - rest a y w| ≤ a^2*(high x y + high z w) := by
  apply (abs_sub_le _ (rest a y z) _).trans
  rw [← rest_sub ha hx hy hz,rest_comm a y z,rest_comm a y w,
    ← rest_sub ha hz hw hy,mul_add]
  simpa only [mul_one] using add_le_add (rest_diff ha hx hy hz) (rest_diff ha hz hw hy)

lemma rest_bound (ha : Small a) (hx : Cube x) (hy : Cube y) : |rest a x y| ≤ 3*a^2 := by
  have he : Bdd (0 : Box H) 0 := ⟨fun _ => measurable_const,by simp⟩
  have hl := rest_diff ha hx he hy
  have hi := high_bound hx (show Cube (0:Box H) from ⟨fun _ => measurable_const, by simp⟩)
  rw [sub_zero,mul_one] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left hi (sq_nonneg a)).trans_eq (mul_comm _ _))

end
end OddSpin.Moment
