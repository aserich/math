module
public import Bethe.Gibbs

@[expose] public section
namespace Bethe
noncomputable section
open Real Finset
open scoped Classical

/-- Throughout the calculation c is q-1. -/
def floorProb (c : ℝ) := 1 / (1+c)
def Allowed (c x : ℝ) := x ∈ Set.Icc (floorProb c) 1
def UnitProb (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1

variable {c w x y u v : ℝ}

theorem floor_pos (hc : 0 < c) : 0 < floorProb c := by unfold floorProb; positivity
theorem floor_lt (hc : 0 < c) : floorProb c < 1 :=
  (div_lt_iff₀ (by positivity : 0 < 1+c)).mpr (by linarith)
theorem floor_allowed (hc : 0 < c) : Allowed c (floorProb c) := ⟨le_rfl,(floor_lt hc).le⟩
theorem one_allowed (hc : 0 < c) : Allowed c 1 := ⟨(floor_lt hc).le,le_rfl⟩
theorem Allowed.pos (h : Allowed c x) (hc : 0 < c) : 0 < x := (floor_pos hc).trans_le h.1
theorem Allowed.unit (h : Allowed c x) (hc : 0 < c) : UnitProb x := ⟨(h.pos hc).le,h.2⟩

namespace Channel

def same (c x y : ℝ) := x*y+(1-x)*(1-y)/c
def M (c w x y : ℝ) := 1+w*same c x y
def plus (w x : ℝ) := 1+w*x
def minus (c w x : ℝ) := 1+w*(1-x)/c
def slope (c x : ℝ) := x-(1-x)/c
def shift (c w x : ℝ) := log (plus w x / minus c w x)

theorem same_symm (c x y : ℝ) : same c x y = same c y x := by unfold same; ring
theorem symm (c w x y : ℝ) : M c w x y = M c w y x := by rw [M,M,same_symm]

theorem same_nonneg (hc : 0 < c) (hx : UnitProb x) (hy : UnitProb y) :
    0 ≤ same c x y := add_nonneg (mul_nonneg hx.1 hy.1)
  (div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)) hc.le)

theorem slope_nn (hc : 0 < c) (hx : Allowed c x) : 0 ≤ slope c x := by
  rw [slope,sub_nonneg,div_le_iff₀ hc]
  linarith only [(div_le_iff₀ (show 0 < 1+c by positivity)).mp hx.1]

theorem slope_le (hc : 0 < c) (hx : UnitProb x) : slope c x ≤ x :=
  sub_le_self _ (div_nonneg (sub_nonneg.mpr hx.2) hc.le)

theorem same_diff (c x y u : ℝ) : same c x y - same c u y = (x-u)*slope c y := by
  unfold same slope; ring

theorem same_mono (hc : 0 < c) (hy : Allowed c y) (h : x ≤ u) :
    same c x y ≤ same c u y := by
  rw [← sub_nonneg,same_diff]
  exact mul_nonneg (sub_nonneg.mpr h) (slope_nn hc hy)

theorem same_mono₂ (hc : 0 < c) (hy : Allowed c y) (hu : Allowed c u) (h : x ≤ u) (h' : y ≤ v) :
    same c x y ≤ same c u v := by
  refine (same_mono hc hy h).trans ?_
  rw [same_symm c u y,same_symm c u v]
  exact same_mono hc hu h'

theorem same_le (hc : 0 < c) (hx : UnitProb x) (hy : Allowed c y) : same c x y ≤ y :=
  (same_mono hc hy hx.2).trans_eq (by simp [same])

theorem same_floor (hc : 0 < c) (y : ℝ) : same c (floorProb c) y = floorProb c := by
  unfold same floorProb; field_simp; ring

theorem pos (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) : 0 < M c w x y :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hw (same_nonneg hc hx hy))

theorem plus_pos (hw : 0 ≤ w) (hx : UnitProb x) : 0 < plus w x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hw hx.1)

theorem minus_pos (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) : 0 < minus c w x :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hw (sub_nonneg.mpr hx.2)) hc.le)

theorem minus_le (hc : 0 < c) (hw : 0 ≤ w) (hx : Allowed c x) : minus c w x ≤ plus w x := by
  unfold minus plus
  rw [← sub_nonneg,show 1+w*x-(1+w*(1-x)/c) = w*slope c x by unfold slope; ring]
  exact mul_nonneg hw (slope_nn hc hx)

theorem shift_nn (hc : 0 < c) (hw : 0 ≤ w) (hx : Allowed c x) : 0 ≤ shift c w x :=
  log_nonneg ((one_le_div (minus_pos hc hw (hx.unit hc))).mpr (minus_le hc hw hx))

theorem shift_eq (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) :
    shift c w x = log (plus w x) - log (minus c w x) :=
  log_div (plus_pos hw hx).ne' (minus_pos hc hw hx).ne'

theorem shift_mul (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) :
    minus c w x * exp (shift c w x) = plus w x := by
  rw [shift,exp_log (div_pos (plus_pos hw hx) (minus_pos hc hw hx))]
  exact mul_div_cancel₀ _ (minus_pos hc hw hx).ne'

theorem split (c w x y : ℝ) :
    M c w x y = x * plus w y + (1-x)*minus c w y := by
  unfold M same plus minus; ring

theorem det (hc : 0 < c) (w x y u v : ℝ) :
    M c w u v*M c w x y - M c w x v*M c w u y =
    (w*(1+c+w)/c)*((x-u)*(y-v)) := by
  unfold M same; field_simp; ring

theorem shared (hc : 0 < c) (hw : 0 ≤ w) (hu : Allowed c u) (hv : Allowed c v)
    (hx : Allowed c x) :
    w^2 * slope c u * slope c v * (x*(1-x)) ≤
      M c w u v * (1+w-M c w x x) := by
  have hpos := pos hc hw (hu.unit hc) (hv.unit hc)
  have hs : w*(slope c u * slope c v) ≤ M c w u v := by
    have h := mul_le_mul (slope_le hc (hu.unit hc)) (slope_le hc (hv.unit hc))
      (slope_nn hc hv) (hu.pos hc).le
    have ha := h.trans (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)) hc.le))
    exact (mul_le_mul_of_nonneg_left ha hw).trans (le_add_of_nonneg_left zero_le_one)
  have hn : 0 ≤ w * (x*(1-x)) :=
    mul_nonneg hw (mul_nonneg (hx.pos hc).le (sub_nonneg.mpr hx.2))
  have hl := (same_le hc (hx.unit hc) hx)
  have h1 := mul_le_mul_of_nonneg_left (show x*(1-x) ≤ 1-same c x x by nlinarith [hx.2]) hw
  exact (show _ = w*(slope c u*slope c v)*(w*(x*(1-x))) by ring).trans_le
    ((mul_le_mul hs h1 hn hpos.le).trans_eq (by unfold M; ring))

theorem marginal_choice (hc : 0 < c) (hw : 0 ≤ w) (hx : Allowed c x) (hy : Allowed c y) :
    ∃ u v, Allowed c u ∧ Allowed c v ∧ x*M c w u v = u*plus w v ∧
      v ≤ y ∧ (u = floorProb c ∨ v = y) := by
  let a := floorProb c
  let f (u v : ℝ) := u*plus w v - x*M c w u v
  have h0 : f a a ≤ 0 := by
    have h : M c w a a = plus w a := by rw [M,same_floor hc]; rfl
    unfold f; rw [h]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hx.1
      (plus_pos hw ((floor_allowed hc).unit hc)).le)
  have h1 : 0 ≤ f 1 y := by
    have h : M c w 1 y = plus w y := by simp [M,same,plus]
    unfold f; rw [h]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx.2 (plus_pos hw (hy.unit hc)).le)
  rcases le_total 0 (f a y) with h|h
  · obtain ⟨v,hv,hz⟩ := intermediate_value_Icc hy.1
      (show ContinuousOn (f a) _ by unfold f M same plus; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h0,h⟩)
    exact ⟨a,v,floor_allowed hc,⟨hv.1,hv.2.trans hy.2⟩,(sub_eq_zero.mp hz).symm,hv.2,Or.inl rfl⟩
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc (floor_lt hc).le
    (show ContinuousOn (fun u => f u y) _ by unfold f M same plus; fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h,h1⟩)
  exact ⟨u,y,hu,hy,(sub_eq_zero.mp hz).symm,le_rfl,Or.inr rfl⟩

end Channel
end
end Bethe
