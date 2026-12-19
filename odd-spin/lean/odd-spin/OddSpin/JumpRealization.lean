module
public import OddSpin.SignalLevel
public import OddSpin.Thinning

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Realizing any monotone step variance profile
Spend mass q at a height with jump q, reveal a fair sign there,
and keep the unused mass unpolarized. The construction also works
with a root jump, coincident cuts, and zero remaining budget. -/
open Heat Set Real OneStep
variable {ms : List ℝ} {a b c m : ℝ}

lemma blend_centered (hm : Allowed ((m::ms)++[1]))
    (x y : Trial (m::ms)) (hx : mean x sign = 0) (hy : mean y sign = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : Trial (m::ms), mean z sign = 0 ∧
      ∀ t, (a+b)*twice z t = a*twice x t + b*twice y t := by
  rcases ha.eq_or_lt with h|hp
  · exact ⟨y,hy,by simp [←h]⟩
  rcases hb.eq_or_lt with h|hq
  · exact ⟨x,hx,by simp [←h]⟩
  have he : b/(a+b) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ hp)⟩
  let z : Trial (m::ms) := node m (blend he (kids x) (kids y))
  have hz : mean z sign = 0 := by
    rw [mean] at hx hy
    rw [show z = node m (blend he (kids x) (kids y)) from rfl,mean,kids_node,blend_avg,hx,hy]
    ring
  refine ⟨z,hz,fun t => ?_⟩
  rw [twice_node z hm,twice_node x hm,twice_node y hm]
  split
  · rw [show z = node m (blend he (kids x) (kids y)) from rfl,kids_node,blend_avg]
    field_simp; ring
  simp [hx,hy,hz]

lemma Rises.realize (s : Rises ms) (h : Levels c (ms++[1])) (hs : s.total ≤ b) :
    ∃ x : Trial ms, mean x sign = 0 ∧
      ∀ t ∈ Ico (0:ℝ) 1, b * twice x t = s.up t := by
  induction s generalizing c b with
  | nil =>
    refine ⟨constantSpin [] 0,constant_mean _ (by norm_num),fun t ht => ?_⟩
    rw [constant_twice h.ok (by norm_num) ht.2]; simp [up]
  | @push m q ms s ih =>
    rw [total] at hs
    have hg : Levels m.val (ms++[1]) := h.2
    have hu : s.total ≤ b-q.val := by linarith
    have hv : 0 ≤ b-q.val := (s.bounds 0).1.trans ((s.bounds 0).2.trans hu)
    obtain ⟨x,hx,ht⟩ := ih hg hu
    obtain ⟨z,hz,hz'⟩ := blend_centered h.ok (revealAt m ms 1) (delay m x)
      (reveal_mean _ _ (by norm_num)) ((delay_mean ..).trans hx) q.property.1 hv
    refine ⟨z,hz,fun t ht' => ?_⟩
    have he := hz' t
    rw [show q.val+(b-q.val) = b by ring, reveal_twice h.ok (by norm_num) ht'.2,
      delay_twice m.property.2 x hx t hg.ok] at he
    rw [up,he]
    split
    · rw [ht t ht']; ring
    next h =>
      rw [s.before (fun j hj => (lt_of_not_ge h).trans_le (levels_ge hg j hj))]; ring

theorem Rises.variance_mark (s : Rises (0::ms)) (ho : ordered ms) (hs : s.total ≤ 1) :
    ∃ y : Mark ms, ∀ t ∈ Ico (0:ℝ) 1, Moment.pair (vec y) t = s.up t := by
  obtain ⟨y,_,h⟩ := s.realize (levels_of_ordered ho) hs
  exact ⟨y,fun t ht => by change twice y t = s.up t; simpa only [one_mul] using h t ht⟩


end
end OddSpin.Layer
