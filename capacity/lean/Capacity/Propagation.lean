module

public import Capacity.Line

/-! A uniform finite round bound for actual density evolution on every
finite input table satisfying the common Shannon inequalities. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (w : ℕ) [NeZero w]

theorem budget (t L J : ℕ) :
    (∑ j ∈ range J, (P.a Q w t (L+j)+P.b Q w t (L+j))) ≤ 2*P.C*w := by
  let f (z : ℕ) := P.E (P.wall Q w t z)
  let g (z : ℕ) := P.E (receive (P.lefts Q w t z))
  have ha (z : ℕ) : (w:ℝ)*P.a Q w t z = ∑ j ∈ range w,(f z - f (z-j)) := by
    have hh := P.average_E w (fun j ↦ P.wall Q w t (z-j))
    rw [a,mul_sub,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    exact congrArg ((w:ℝ)*f z - ·) hh
  have hb (z : ℕ) : (w:ℝ)*P.b Q w t z = ∑ j ∈ range w,(g (z+j)-g z) := by
    have hh := P.average_E w (fun j ↦ receive (P.lefts Q w t (z+j)))
    rw [b,mul_sub,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    exact congrArg (· - (w:ℝ)*g z) hh
  have hx := avg_left (NeZero.pos w) f _ (fun z ↦ P.E_range _) ha (L+J)
  have hy := avg_right (NeZero.pos w) g _ (fun z ↦ P.E_range _) hb (L+J)
  rw [sum_range_add] at hx hy
  rw [sum_add_distrib]
  linarith only [hx,hy,sum_nonneg (s:=range L) (fun z _ ↦ P.a_nn Q w t z),
    sum_nonneg (s:=range L) (fun z _ ↦ P.b_nn Q w t z)]

def η := ((31:ℝ)⁻¹)^(4*P.D)/2

omit [Fintype ι] [DecidableEq ι] in
theorem η_pos : 0 < P.η := by unfold η; positivity

structure Steps (P : Layout ι) (δ : ℝ) (w L J T : ℕ) : Prop where
  slack : 0 < δ
  length : 0 < L
  span_pos : 0 < J
  time_pos : 0 < T
  width : P.C/w ≤ δ*P.η/4
  span : 4*P.C*w ≤ J*(δ*P.η)/4
  time : ((L+J:ℕ):ℝ)*P.C ≤ T*(w*(δ*P.η/4))

theorem propagate {δ : ℝ} {L J T : ℕ}
    (hs : P.Steps δ w L J T) (hm : P.Meets Q δ) (i : ι) (q : Bool) :
    (P.wall Q w T L i q).Z ≤ 2*((31:ℝ)⁻¹)^2 := by
  refine saturation (c:=P.system Q) (w:=w) (L:=L) (D:=P.D)
    (NeZero.pos w) hs.span_pos hs.time_pos (P.line Q w)
    (P.a Q w) (P.b Q w) hs.slack (γ:=δ*P.η) rfl hs.width hs.span hs.time
    (P.initial_cost Q w) ?_ (P.tick_nn Q w) ?_ ?_ (fun _ _ ↦ rfl)
    (fun t ↦ P.budget Q w t L J) i (mem_univ i)
    (P.localData Q w hm hs.length)
    (fun t z ↦ (P.wall Q w t z i q).Z)
    (fun t z ↦ (receive (P.lefts Q w t z) i false).Z) ?_ ?_ ?_ ?_ ?_
  · intro t j
    exact (sub_le_self _ (P.J_range _).1).trans (P.J_range _).2
  · intro j;exact (P.E_range _).2
  · intro j;exact (P.E_range _).1
  · intro _ _;exact (Ch.Z_range _).1
  · intro t a b h; exact Ch.Z_anti (P.wall_space Q w t h i q)
  · intro z a b h; exact Ch.Z_anti (P.wall_time Q w h z i q)
  · intro t z j _
    have ha := average_Z w (fun k ↦ P.wall Q w t (z+j-k)) i q
    exact ha.symm.trans_le (mul_le_mul_of_nonneg_left
      (Row.lower (P.lefts Q w t (z+j) i) q false) (Nat.cast_nonneg w))
  · intro t z hz
    have he : (∑ j ∈ range w, (receive (P.lefts Q w t (z+j)) i false).Z) / w =
        (P.replies Q w t z i false).Z := by
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne w))).mpr
        (by rw [mul_comm];exact (average_Z w (fun j ↦ receive (P.lefts Q w t (z+j))) i false).symm)
    change _ ≤ (P.punct (P.replies Q w t z i false)).residual fair
    rw [he,← P.punct_Z]
    exact le_trans (by linarith only [sq_nonneg ((P.punct (P.replies Q w t z i false)).Z)])
      (Ch.Z_entropy _)

end Layout
end
end Capacity

