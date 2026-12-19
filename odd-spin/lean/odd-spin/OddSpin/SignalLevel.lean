module
public import OddSpin.Bias

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A single mark switched on at a prescribed level -/
open Real Heat Set OneStep
variable {ms : List ℝ} {a r t m x b : ℝ}

def revealAt (m : ℝ) (ms : List ℝ) (r : ℝ) : Trial (m::ms) :=
  node m (coin 1 1 one_pos one_pos (constantSpin ms r) (constantSpin ms (-r)))

def delay (m : ℝ) (x : Trial ms) : Trial (m::ms) := node m (Law.point x)

lemma reveal_mean (m : ℝ) (ms : List ℝ) (hr : |r|≤1) :
    mean (revealAt m ms r) sign = 0 := by
  rw [revealAt,mean,kids_node,coin_avg,constant_mean _ hr,
    constant_mean _ (by rwa [abs_neg])]
  ring

lemma reveal_twice (hm : Allowed ((m::ms)++[1])) (hr : |r|≤1) (ht : t<1) :
    twice (revealAt m ms r) t = if m≤t then r^2 else 0 := by
  rw [twice_node _ hm,reveal_mean _ _ hr,revealAt,kids_node,coin_avg,
    constant_twice hm.tail hr ht,constant_twice hm.tail (by rwa [abs_neg]) ht]
  split <;> ring

lemma delay_mean (m : ℝ) (y : Trial ms) : mean (delay m y) sign = mean y sign := by
  rw [delay,mean,kids_node,Law.point_avg]

lemma delay_twice (hm : m≤1) (y : Trial ms) (hy : mean y sign=0)
    (t : ℝ) (ho : Allowed (ms++[1])) :
    twice (delay m y) t = if m≤t then twice y t else 0 := by
  have h₀ : Allowed ((m::ms)++[1]) := by
    intro r hr; rcases List.mem_cons.mp hr with rfl|h
    · exact hm
    exact ho _ h
  rw [twice_node _ h₀,delay_mean,hy,delay,kids_node,Law.point_avg]
  simp

def constantExp : (ms : List ℝ) → ℝ → ℝ → Hier ms
  | [],x,b => exponential x b
  | _::ms,x,b => Law.point (constantExp ms x b)

lemma encoded_step (ms : List ℝ) (ha : |a|<1) (hr : |r| ≤ 1) (he : a*r=tanh x) :
    encode ha ms (constantSpin ms r) = constantExp ms x (offset x) := by
  induction ms with
  | nil =>
    have hp : 1+tanh x = exp (x-offset x) := by
      rw [tanh_eq_sinh_div_cosh,offset,exp_sub,exp_log (cosh_pos _),←cosh_add_sinh]
      field_simp
    have hn : 1-tanh x = exp (-x-offset x) := by
      rw [tanh_eq_sinh_div_cosh,offset,exp_sub,exp_log (cosh_pos _),←cosh_sub_sinh]
      field_simp
    simp only [encode,constantSpin,field,polarized_pol hr,he,hp,hn,constantExp,exponential]
  | cons m ms ih =>
    rw [constantSpin,constantExp,encode,kids_node]
    apply Law.eq (by simp) (by simp)
    intro f; simp only [Law.map_avg,Law.point_avg,ih]

def signPair (m : ℝ) (ms : List ℝ) (h : ℝ) : Hier (m::ms) :=
  (signsLaw h 1).map fun z => constantExp ms z (offset h)

lemma encode_reveal (m : ℝ) (ms : List ℝ) (ha : |a|<1) (hr : |r| ≤ 1)
    (he : a*r=tanh x) :
    encode ha (m::ms) (revealAt m ms r) = signPair m ms x := by
  rw [encode,revealAt,kids_node,signPair]
  apply Law.eq (by simp) (by simp)
  intro f
  have e : a * -r = tanh (-x) := by rw [mul_neg,he,tanh_neg]
  simp only [Law.map_avg,coin_avg,signsLaw_one,encoded_step ms ha hr he,
    encoded_step ms ha (by rwa [abs_neg] : |-r| ≤ 1) e,offset,cosh_neg]
  norm_num

lemma reveal_flip (ha : |a|<1) (hr : |r| ≤ 1) (he : a*r=tanh x) (m : ℝ) (ms : List ℝ) :
    encode (t:=-a) (by rwa [abs_neg]) (m::ms) (revealAt m ms r) = signPair m ms x := by
  rw [encode_reveal m ms _ hr (show -a*r=tanh (-x) by rw [neg_mul,he,tanh_neg]),
    signPair,signPair]
  apply Law.eq (by simp) (by simp)
  intro f
  simp only [Law.map_avg,signsLaw_one,neg_neg,offset,cosh_neg]
  rw [add_comm]

lemma encode_delay (m : ℝ) (ha : |a|<1) (y : Trial ms) :
    encode ha (m::ms) (delay m y) = Law.point (encode ha ms y) := by
  rw [encode,delay,kids_node]
  apply Law.eq (by simp) (by simp)
  intro f; simp


end
end OddSpin.Layer
