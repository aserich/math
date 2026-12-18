module
public import Bethe.SharpBracket
@[expose] public section
namespace Bethe.Gain
noncomputable section
open Finset Real
open scoped Classical

variable {c s σ W : ℝ} {R g : ℕ}

def scale (c : ℝ) (R : ℕ) := (R:ℝ) * (if c < 1 then (R:ℝ) else sqrt R)
def major (c W : ℝ) := 16 * (12 / factor c W)^6

theorem scale_range (c : ℝ) (hr : 0 < R) :
    1 ≤ scale c R ∧ scale c R ≤ (R:ℝ)^2 := by
  have h : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hs := Real.one_le_sqrt.mpr h
  have he := Real.sq_sqrt (Nat.cast_nonneg R)
  unfold scale; split <;> constructor <;> nlinarith

theorem scale_pos (c : ℝ) (hr : 0 < R) : 0 < scale c R :=
  zero_lt_one.trans_le (scale_range c hr).1

theorem scale_ratio (c : ℝ) (hr : 0 < R) (hg : g ≤ 7*R) :
    scale c g ≤ 49*scale c R := by
  have h : (g:ℝ) ≤ 7*R := by exact_mod_cast hg
  have he : sqrt g ≤ 7*sqrt R := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [h,Nat.cast_nonneg R (α:=ℝ)]
  unfold scale; split
  · nlinarith
  exact (mul_le_mul h he (by positivity) (by positivity)).trans_eq (by ring)

theorem choose (c : ℝ) (hr : 0 < R) (hs : 0 < s) (hr' : s ≤ R) :
    ∃ t σ : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ s ∧ 0 < σ ∧ σ ≤ 1 ∧ σ^2 ≤ t ∧
      (¬c < 1 → σ^3 ≤ t^2) ∧ 1 + scale c R*s ≤ 2*(1+(R:ℝ)*σ)^3 := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hz (a : ℝ) (ha : 0 ≤ a) : 1 ≤ (1+a)^3 ∧ a^2 ≤ (1+a)^3 ∧ a^3 ≤ (1+a)^3 := by
    exact ⟨one_le_pow₀ (by linarith),by nlinarith [pow_nonneg ha 3],by nlinarith⟩
  rcases le_total 1 s with h|h
  · refine ⟨1,1,one_pos,le_rfl,h,one_pos,le_rfl,by norm_num,by norm_num,?_⟩
    rw [mul_one]
    have hh := mul_le_mul (scale_range c hr).2 hr' hs.le (sq_nonneg _)
    obtain ⟨ha,_,hb⟩ := hz R (by positivity)
    linarith only [ha,hb,hh]
  by_cases hl : c < 1
  · refine ⟨s,sqrt s,hs,h,le_rfl,Real.sqrt_pos_of_pos hs,?_,(sq_sqrt hs.le).le,
      fun hn => (hn hl).elim,?_⟩
    · nlinarith [sq_sqrt hs.le]
    obtain ⟨ha,hb,_⟩ := hz ((R:ℝ)*sqrt s) (by positivity)
    rw [scale,ite_eq_left hl]
    rw [mul_pow,sq_sqrt hs.le] at hb
    linarith only [ha,hb]
  let z := s ^ (2/3:ℝ)
  have hz0 : 0 < z := rpow_pos_of_pos hs _
  have hz1 : z ≤ 1 := rpow_le_one hs.le h (by norm_num)
  have hcube : z^3 = s^2 := by
    unfold z; rw [← rpow_mul_natCast hs.le]; norm_num
  refine ⟨s,z,hs,h,le_rfl,hz0,hz1,?_,fun _ => hcube.le,?_⟩
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) hs.le
    calc
      (z^2)^2 = z*z^3 := by ring
      _ ≤ z^3 := mul_le_of_le_one_left (by positivity) hz1
      _ = _ := hcube
  obtain ⟨ha,_,hb⟩ := hz ((R:ℝ)*z) (by positivity)
  have he : (scale c R*s)^2 = ((R:ℝ)*z)^3 := by
    rw [scale,ite_eq_right hl,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),hcube];ring
  have hu : scale c R*s ≤ (1+(R:ℝ)*z)^3 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [he]; exact hb.trans (by nlinarith only [ha])
  linarith only [hu,ha]

theorem major_bound (c : ℝ) (hW : 0 ≤ W) (hr : 0 < R) (hs : 0 < σ) (hs' : σ ≤ 1)
    (h : 1+scale c R*s ≤ 2*(1+(R:ℝ)*σ)^3) (hs0 : 0 < s) :
    err c W σ (R-1) ≤ major c W / (1+scale c R*s)^2 := by
  have hq := scale_pos c hr
  obtain ⟨hl,hu⟩ := strength_bounds c hW
  have ha : 0 < factor c W := by unfold factor; positivity
  have hb : factor c W ≤ 1 := by unfold factor;linarith
  let v := (↑(R-1):ℝ) * (factor c W * σ)
  have hv : 0 ≤ v := by unfold v; positivity
  have h1 : (1+(R:ℝ)*σ) ≤ 12 / factor c W * exp (v/6) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    have he : (↑(R-1):ℝ) = (R:ℝ) - 1 := by rw [Nat.cast_sub hr,Nat.cast_one]
    have hk : v = ((R:ℝ)-1)*(factor c W*σ) := by unfold v;rw [he]
    linarith only [hk,add_one_le_exp (v/6),hb,mul_le_of_le_one_right ha.le hs',hv]
  have h2 := pow_le_pow_left₀ (by positivity) h1 6
  rw [mul_pow,← exp_nat_mul,show (↑(6:ℕ):ℝ)*(v/6)=v by push_cast;ring] at h2
  rw [err,neg_mul,show (↑(R-1):ℝ) * (factor c W * σ) = v from rfl,exp_neg,
    ← div_eq_mul_inv,major,div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [h2,pow_le_pow_left₀ (by positivity) h 2]

end
end Bethe.Gain
