module
public import Bethe.Binary

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

def avg (p a b : ℝ) := (1-p)*a+p*b
def cost (p a b : ℝ) := negMulLog (avg p a b) - avg p (negMulLog a) (negMulLog b)
def info (p a b : ℝ) := h (avg p a b) - avg p (h a) (h b)
def jointH (a b : ℝ) := negMulLog a + negMulLog b - negMulLog (a+b)

variable {p a b c d : ℝ}

theorem avg_nn (hp : UnitProb p) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ avg p a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) ha) (mul_nonneg hp.1 hb)

theorem avg_sub (p a b : ℝ) : 1-avg p a b = avg p (1-a) (1-b) := by unfold avg;ring

theorem avg_unit (hp : UnitProb p) (ha : UnitProb a) (hb : UnitProb b) : UnitProb (avg p a b) :=
  ⟨avg_nn hp ha.1 hb.1,sub_nonneg.mp ((avg_sub ..).trans_ge (avg_nn hp
    (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)))⟩

theorem avg_mono (hp : UnitProb p) (ha : a ≤ c) (hb : b ≤ d) : avg p a b ≤ avg p c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hb hp.1)

@[simp] theorem avg_const (p a : ℝ) : avg p a a = a := by unfold avg;ring
@[simp] theorem cost_const (p a : ℝ) : cost p a a = 0 := by simp [cost]

theorem cost_nn (hp : UnitProb p) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ cost p a b :=
  sub_nonneg.mpr (concaveOn_negMulLog.2 ha hb (sub_nonneg.mpr hp.2) hp.1 (by ring))

theorem info_eq (p a b : ℝ) : info p a b = cost p a b + cost p (1-a) (1-b) := by
  unfold info h cost; rw [avg_sub]; unfold avg;ring

theorem info_nn (hp : UnitProb p) (ha : UnitProb a) (hb : UnitProb b) : 0 ≤ info p a b := by
  rw [info_eq]
  exact add_nonneg (cost_nn hp ha.1 hb.1) (cost_nn hp (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))

theorem cost_joint (p a b : ℝ) :
    cost p a b = a * negMulLog (1-p) + b * negMulLog p - jointH ((1-p)*a) (p*b) := by
  unfold cost jointH avg;rw [negMulLog_mul,negMulLog_mul p];ring

theorem joint_cross {x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : 0 < a → 0 < x) (h2 : 0 < b → 0 < y) :
    jointH a b ≤ -(a*log (x/(x+y)) + b*log (y/(x+y))) := by
  rcases (add_nonneg ha hb).eq_or_lt with hh|hh
  · have h0 : a = 0 := by linarith
    have h0' : b = 0 := by linarith
    simp [jointH,h0,h0']
  have hxy : 0 < x+y := by
    rcases ha.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos hx (h2 (by linarith))
    exact add_pos_of_pos_of_nonneg (h1 h) hy
  let P : Dist Bool := ⟨fun i => (if i then a else b)/(a+b),
    fun i => div_nonneg (by split <;> assumption) hh.le,by simp [← add_div,hh.ne']⟩
  let Q : Dist Bool := ⟨fun i => (if i then x else y)/(x+y),
    fun i => div_nonneg (by split <;> assumption) hxy.le,by simp [← add_div,hxy.ne']⟩
  have hs : ∀ i, 0 < P i → 0 < Q i := by
    intro i hi
    cases i
    · exact div_pos (h2 (by simpa using (lt_div_iff₀ hh).mp hi)) hxy
    exact div_pos (h1 (by simpa using (lt_div_iff₀ hh).mp hi)) hxy
  have h := mul_le_mul_of_nonneg_left (Dist.support_cross P Q hs) hh.le
  change (a+b) * (∑ i : Bool, negMulLog ((if i then a else b)/(a+b))) ≤
    (a+b) * (∑ i : Bool, ((if i then a else b)/(a+b)) * -log ((if i then x else y)/(x+y))) at h
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at h
  have e (z : ℝ) : (a+b)*negMulLog (z/(a+b)) = negMulLog z - z/(a+b)*negMulLog (a+b) := by
    rw [eq_sub_iff_add_eq,add_comm,← negMulLog_mul,mul_div_cancel₀ _ hh.ne']
  rw [mul_add,e,e,mul_add (a+b) (_ * -_),← mul_assoc,← mul_assoc (a+b) (b / _),
    mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne'] at h
  have he : a/(a+b)*negMulLog (a+b)+b/(a+b)*negMulLog (a+b) = negMulLog (a+b) := by
    rw [← add_mul,← add_div,div_self hh.ne',one_mul]
  unfold jointH;linarith only [h,he]

theorem joint_eq (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jointH a b = -(a * log (a/(a+b)) + b * log (b/(a+b))) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    rcases hb.eq_or_lt with h'|h'
    · simp [jointH,← h']
    simp [jointH,h'.ne']
  rcases hb.eq_or_lt with h'|h'
  · simp [jointH,← h',h.ne']
  rw [log_div h.ne' (by positivity),log_div h'.ne' (by positivity)]
  unfold jointH negMulLog; ring

theorem joint_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    jointH a b + jointH c d ≤ jointH (a+c) (b+d) := by
  rw [joint_eq (add_nonneg ha hc) (add_nonneg hb hd)]
  have h1 := joint_cross ha hb (add_nonneg ha hc) (add_nonneg hb hd)
    (fun h => add_pos_of_pos_of_nonneg h hc) (fun h => add_pos_of_pos_of_nonneg h hd)
  have h2 := joint_cross hc hd (add_nonneg ha hc) (add_nonneg hb hd)
    (fun h => add_pos_of_nonneg_of_pos ha h) (fun h => add_pos_of_nonneg_of_pos hb h)
  linarith only [h1,h2]

theorem cost_add (hp : UnitProb p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cost p (a+c) (b+d) ≤ cost p a b + cost p c d := by
  have hn := sub_nonneg.mpr hp.2
  rw [cost_joint,cost_joint,cost_joint,mul_add (1-p),mul_add p]
  linarith only [joint_add (mul_nonneg hn ha) (mul_nonneg hp.1 hb)
    (mul_nonneg hn hc) (mul_nonneg hp.1 hd)]

end
end Bethe
