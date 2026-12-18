module
public import Selection.Refine

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q r : Dist S} {μ ν ξ : Trial S}
  {a b : ℝ} {f g : Dist S → ℝ} {u v : S → ℝ}

def xl (x : ℝ) := x * log x

theorem xl_mul (x y : ℝ) : xl (x*y) = x * xl y + xl x * y := by
  by_cases hx : x = 0
  · simp [hx,xl]
  by_cases hy : y = 0
  · simp [hy,xl]
  rw [xl,Real.log_mul hx hy,xl,xl]
  ring

theorem c_xl (i : S) : CTest (fun p : Dist S => xl (p i)) := by
  refine ⟨continuous_mul_log.comp (Dist.continuous_apply i),?_⟩
  intro p q r a b ha hb he h
  rw [h i]
  exact strictConvexOn_mul_log.convexOn.2
    (show p i ∈ Set.Ici 0 from p.nn i) (q.nn i) ha hb he

def two (x y : ℝ) : Bool → ℝ
  | false => x
  | true => y

def ent2 (p : Dist Bool) := xl (p false) + xl (p true)

theorem c_ent2 : CTest ent2 := (c_xl false).add (c_xl true)

theorem sum_two (v : Bool → ℝ) : total v = v false + v true := by
  simp [total,add_comm]

theorem weighted_ent2 {u : Bool → ℝ} (hu : 0 ≤ u) :
    weighted (atom false) ent2 u = xl (u false) + xl (u true) - xl (total u) := by
  let p := posterior (atom false) u
  have he (i : Bool) : xl (u i) = total u * xl (p i) + xl (total u) * p i :=
    (congrArg xl (post_mul (atom false) hu i)).symm.trans (xl_mul _ _)
  have hp : p false + p true = 1 := (sum_two p).symm.trans (total_dist p)
  rw [weighted_eq _ _ hu,he false,he true]
  change total u * (xl (p false) + xl (p true)) = _
  linarith [congrArg (xl (total u) * ·) hp]

theorem two_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ two x y := by
  intro i
  cases i
  · exact hx
  · exact hy

def gap (a b x y : ℝ) := a * phi x + b * phi y - phi (a*x + b*y)

theorem gap_identity (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap a b x y = weighted (atom false) ent2 (two (a*x) (b*y)) - (xl a*x + xl b*y) := by
  rw [weighted_ent2 (two_nn (mul_nonneg ha hx) (mul_nonneg hb hy)),sum_two]
  simp only [two,xl_mul]
  unfold gap phi xl
  linarith

theorem gap_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {x y x' y' s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t=1) :
    gap a b (s*x+t*x') (s*y+t*y') ≤ s * gap a b x y + t * gap a b x' y' := by
  have h := (c_perspective (atom false) c_ent2).2
    (show two (a*x) (b*y) ∈ Set.Ici 0 from two_nn (mul_nonneg ha hx) (mul_nonneg hb hy))
    (two_nn (mul_nonneg ha hx') (mul_nonneg hb hy')) hs ht hd
  have hw : s • two (a*x) (b*y) + t • two (a*x') (b*y') =
      two (a*(s*x+t*x')) (b*(s*y+t*y')) := by
    funext i
    cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,two] <;> ring
  rw [hw,smul_eq_mul,smul_eq_mul] at h
  rw [gap_identity ha hb he (by positivity) (by positivity),gap_identity ha hb he hx hy,
    gap_identity ha hb he hx' hy']
  linarith

theorem E_comb (p : Dist S) (a b : ℝ) (u v : S → ℝ) :
    p.E (a • u + b • v) = a * p.E u + b * p.E v :=
  (p.add (fun i => a * u i) (fun i => b * v i)).trans
    (congrArg₂ (·+·) (p.left u a) (p.left v b))

theorem cone_gap (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) (h : Comb a b p q r) :
    ConeTest (fun v => a * ridge v p + b * ridge v q - ridge v r) := by
  refine ⟨((continuous_const.mul (ridge_v p)).add
    (continuous_const.mul (ridge_v q))).sub (ridge_v r),convex_Ici _,?_⟩
  intro u hu v hv s t hs ht hd
  simp only [ridge,smul_eq_mul,h.average,E_comb]
  exact gap_mix ha hb he (p.nonneg hu) (q.nonneg hu) (p.nonneg hv) (q.nonneg hv) hs ht hd

theorem Regular.gap_gain {L : Rate S} (l : Regular L) (p q r : Dist S) (a b : ℝ) :
    L (fun v => a * ridge v p + b * ridge v q - ridge v r) =
    a * gain L p + b * gain L q - gain L r := by
  have hp : Continuous fun v => a * ridge v p := continuous_const.mul (ridge_v p)
  have hq : Continuous fun v => b * ridge v q := continuous_const.mul (ridge_v q)
  rw [l.sub (f := fun v => a * ridge v p + b * ridge v q) (hp.add hq) (ridge_v r),
    l.add hp hq,l.left _ (ridge_v p),l.left _ (ridge_v q)]
  rfl

theorem Finer.diff_convex {L K : Rate S} (h : Finer L K) (l : Regular L) (k : Regular K) :
    CTest (fun p => gain K p - gain L p) := by
  refine ⟨k.gain_ct.sub l.gain_ct,?_⟩
  intro p q r a b ha hb he hc
  have h' := h _ (cone_gap ha hb he hc)
  rw [l.gap_gain,k.gap_gain] at h'
  linarith

end
end Selection

