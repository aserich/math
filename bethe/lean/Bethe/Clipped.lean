module
public import Bethe.Smooth

@[expose] public section
namespace Bethe.Clip
noncomputable section
open Real
variable {x y t δ p a b : ℝ}

def plane (t x : ℝ) := t - x - x*log t
def core (δ x : ℝ) := plane (max δ x) x
def rem (δ x : ℝ) := negMulLog x - core δ x

theorem under (ht : 0 < t) (hx : 0 ≤ x) : negMulLog x ≤ plane t x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,plane,ht.le]
  have hl := log_le_sub_one_of_pos (div_pos ht h)
  rw [log_div ht.ne' h.ne'] at hl
  have := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at this
  unfold plane negMulLog
  linarith

theorem error (ht : 0 < t) (hx : 0 ≤ x) :
    plane t x - negMulLog x ≤ (x-t)^2/t := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,le_div_iff₀ ht]; simp [plane,sq]
  have hl := log_le_sub_one_of_pos (div_pos h ht)
  rw [log_div h.ne' ht.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl ht.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at hh
  rw [le_div_iff₀ ht]
  unfold plane negMulLog
  linarith only [mul_le_mul_of_nonneg_left hh h.le]

theorem core_eq (h : δ ≤ x) : core δ x = negMulLog x := by
  simp [core,max_eq_right h,plane,negMulLog]

theorem rem_bounds (hd : 0 < δ) (hx : 0 ≤ x) :
    -δ ≤ rem δ x ∧ rem δ x ≤ 0 := by
  unfold rem
  rcases le_total δ x with h|h
  · rw [core_eq h]; constructor <;> linarith
  rw [core,max_eq_left h]
  refine ⟨?_,sub_nonpos.mpr (under hd hx)⟩
  have he := error hd hx
  have hl : (x-δ)^2 / δ ≤ δ := by
    rw [div_le_iff₀ hd]
    nlinarith
  linarith

theorem core_plane (hd : 0 < δ) (ht : δ ≤ t) (hx : 0 ≤ x) :
    core δ x ≤ plane t x := by
  rcases le_total δ x with h|h
  · rw [core_eq h]; exact under (hd.trans_le ht) hx
  have hl := log_le_sub_one_of_pos (div_pos (hd.trans_le ht) hd)
  rw [log_div (hd.trans_le ht).ne' hd.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl hd.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hd.ne'] at hh
  rw [core,max_eq_left h]
  unfold plane
  linarith only [hh,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (log_le_log hd ht))]

theorem rem_support (hd : 0 < δ) (hx : 0 < x) (hy : 0 ≤ y) :
    rem δ y ≤ rem δ x + (log (max δ x) - log x)*(y-x) := by
  rcases le_total δ x with h|h
  · rw [max_eq_right h,sub_self,zero_mul,add_zero,show rem δ x = negMulLog x - core δ x from rfl,core_eq h,sub_self]
    exact (rem_bounds hd hy).2
  rw [max_eq_left h,show rem δ x = negMulLog x - core δ x from rfl,core,max_eq_left h]
  rcases le_total δ y with g|g
  · refine (rem_bounds hd hy).2.trans ?_
    have h1 := under hx hd.le
    unfold plane negMulLog at *
    linarith only [h1,mul_nonneg (sub_nonneg.mpr (log_le_log hx h)) (sub_nonneg.mpr g)]
  rw [rem,core,max_eq_left g]
  have h1 := under hx hy
  unfold plane negMulLog at *
  linarith only [h1]

theorem rem_drop (hd : 0 < δ) (hp : UnitProb p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ rem δ (avg p a b) - avg p (rem δ a) (rem δ b) := by
  rcases hp.1.eq_or_lt with hp0|hp0
  · simp [← hp0,avg]
  rcases hp.2.eq_or_lt with hp1|hp1
  · simp [hp1,avg]
  have hm : 0 < avg p a b ∨ (a = 0 ∧ b = 0) := by
    have hp' := sub_pos.mpr hp1
    rcases ha.eq_or_lt with h|h
    · rcases hb.eq_or_lt with k|k
      · exact .inr ⟨h.symm,k.symm⟩
      left; unfold avg; positivity
    left; unfold avg; positivity
  rcases hm with hm|⟨rfl,rfl⟩
  · have hh := avg_mono hp (rem_support hd hm ha) (rem_support hd hm hb)
    apply sub_nonneg.mpr
    exact hh.trans_eq (by unfold avg; ring)
  simp [avg_const]

theorem core_drop (hd : 0 < δ) (hp : UnitProb p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    core δ (avg p a b) - avg p (core δ a) (core δ b) ∈
      Set.Icc 0 (p*(1-p)*(b-a)^2/δ) := by
  let m := avg p a b
  let t := max δ m
  have ht : δ ≤ t := le_max_left ..
  have aux (x : ℝ) (hx : 0 ≤ x) :
      plane t x - core δ x ≤ (x-m)^2/δ := by
    rcases le_total δ m with hm|hm
    · have h := (error (hd.trans_le hm) hx).trans (div_le_div_of_nonneg_left (sq_nonneg _) hd hm)
      simp only [t,max_eq_right hm]
      linarith only [h,(rem_bounds hd hx).2,show rem δ x = negMulLog x - core δ x from rfl]
    rw [show t = δ from max_eq_left hm]
    rcases le_total δ x with h|h
    · rw [core_eq h]
      exact (error hd hx).trans (div_le_div_of_nonneg_right (by nlinarith) hd.le)
    rw [core,max_eq_left h,sub_self]
    positivity
  have hw : core δ (avg p a b) = avg p (plane t a) (plane t b) := by
    change plane t (avg p a b) = _
    unfold plane avg; ring
  rw [hw]
  refine ⟨sub_nonneg.mpr (avg_mono hp (core_plane hd ht ha) (core_plane hd ht hb)),?_⟩
  have he := avg_mono hp (aux a ha) (aux b hb)
  convert he using 1 <;> simp only [m,avg] <;> ring

def loss (δ a : ℝ) := 2*δ + rem δ a + rem δ (1-a)
def lossCap (δ : ℝ) := 2*δ
def dropLoss (p δ a b : ℝ) := loss δ (avg p a b) - avg p (loss δ a) (loss δ b)
def smooth (p δ a b : ℝ) := info p a b - dropLoss p δ a b

theorem loss_bound (ha : UnitProb a) (hd : 0 < δ) (_ : δ ≤ 1) :
    loss δ a ∈ Set.Icc 0 (lossCap δ) := by
  obtain ⟨l,u⟩ := rem_bounds hd ha.1
  obtain ⟨l',u'⟩ := rem_bounds hd (sub_nonneg.mpr ha.2)
  unfold loss lossCap; constructor <;> linarith

theorem lossCap_nn (hd : 0 < δ) (_ : δ ≤ 1) : 0 ≤ lossCap δ := by unfold lossCap; positivity
theorem smooth_add (p δ a b : ℝ) :
    info p a b = dropLoss p δ a b + smooth p δ a b := by unfold smooth; ring

theorem dropLoss_nn (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    0 ≤ dropLoss p δ a b := by
  have h1 := rem_drop hd hp ha.1 hb.1
  have h2 := rem_drop hd hp (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  unfold dropLoss loss
  rw [avg_sub]
  unfold avg at *
  linarith only [h1,h2]

theorem smooth_range (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    smooth p δ a b ∈ Set.Icc 0 (2 * (p*(1-p)*(b-a)^2/δ)) := by
  obtain ⟨l,u⟩ := core_drop hd hp ha.1 hb.1
  obtain ⟨l',u'⟩ := core_drop hd hp (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  rw [sub_sub_sub_cancel_left,show (a-b)^2=(b-a)^2 by ring] at u'
  unfold smooth dropLoss loss rem info h
  rw [avg_sub]
  unfold avg at *
  constructor <;> linarith only [l,u,l',u']

theorem smooth_nn (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    0 ≤ smooth p δ a b := (smooth_range hp hd ha hb).1

theorem smooth_le (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    smooth p δ a b ≤ 2 * (p*(1-p)*(b-a)^2/δ) := (smooth_range hp hd ha hb).2

end
end Bethe.Clip
