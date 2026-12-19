module
public import OddSpin.FieldSwap

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Identifying the site limit on a fixed mesh -/
open Set Real Moment
variable {ms : List ℝ} {a c : ℝ} {n : ℕ}

def Low (c a : ℝ) (n : ℕ) : Prop := Tiny a ∧ n*a^2=c

def amp (c : ℝ) (n : ℕ) := √(c/n)

lemma amp_limit (c : ℝ) : Tendsto (amp c) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => c/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold amp
  simpa only [sqrt_zero] using h.sqrt

lemma amp_low (hc : 0<c) : ∀ᶠ n in atTop, Low c (amp c n) n := by
  filter_upwards [eventually_gt_atTop 0,(amp_limit c).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/256))] with n hn ht
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨⟨by unfold amp; positivity,le_of_lt ht⟩,?_⟩
  rw [amp,sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']

lemma Low.eq (ha : Low c a n) (hc : 0≤c) : (intensity c a : ℝ) = n := by
  have hp := ha.1.1
  rw [rate_eq hc,div_eq_iff (by positivity)]
  exact ha.2.symm

lemma Low.fluctuations (ha : Low c a n) : a^2*√n=√c*a := by
  rw [←ha.2,Real.sqrt_mul (Nat.cast_nonneg _),sqrt_sq ha.1.1.le]; ring

lemma small_error (ho : ordered ms) (hc : 0≤c) (y : Mark ms) :
    ∃ C : ℝ, ∀ {a n} (ha : Low c a n),
    |value c ha.1 y-(Heat.site c (Heat.law 1 c (pair (vec y))) - c/2)| ≤ C*a := by
  obtain ⟨s,hb,he⟩ := decompose ho y
  obtain ⟨C,hC⟩ := s.revenue ho hc y hb he
  let k := (0::ms).length
  refine ⟨√c+errorMesh k*c+C,?_⟩
  intro a n ha
  have hp := ha.1.1
  have hv := dePoisson_value ho ha.1 y (ha.eq hc)
  rw [ha.fluctuations] at hv
  have hs := all_swap _ _ (s.one_swap ho y he ha.1) n
  have he' : n*(errorMesh k*a^4) ≤ errorMesh k*c*a := by
    rw [←ha.2,show n*(errorMesh k*a^4) = errorMesh k*(n*a^2)*a^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le ha.1.open.2.le (by decide : 2≠0))
      (by unfold errorMesh; positivity)
  have hs' : |Layer.revenue (ms:=ms) (copies (0::ms) (s.chain a 1 0 0) n) -
      Layer.revenue (copiesOf ha.1 y n)| ≤ errorMesh k*c*a := hs.trans he'
  have hi := hC ha.1 ha.2
  rw [abs_le] at hv hs' hi ⊢
  constructor <;> linarith

open Classical in
def fromMesh (c : ℝ) (y : Mark ms) (n : ℕ) :=
  if h : Low c (amp c n) n then value c h.1 y else 0

lemma small_limit (ho : ordered ms) (hc : 0<c) (y : Mark ms) :
    Tendsto (fromMesh c y) atTop (𝓝 (Heat.site c (Heat.law 1 c (pair (vec y))) - c/2)) := by
  obtain ⟨C,hC⟩ := small_error ho hc.le y
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (by simpa only [mul_zero] using (amp_limit c).const_mul C :
      Tendsto (fun n => C*amp c n) atTop (𝓝 0))
  filter_upwards [amp_low hc] with n hn
  rw [fromMesh,dite_eq_left hn,dist_eq]
  exact hC hn

def gaussian (c : ℝ) (y : Mark ms) := Heat.site c (Heat.law 1 c (pair (vec y)))-c/2

theorem site_value (ho : ordered ms) (hc : 0<c) (ha : Tiny a) (y : Mark ms) :
    |value c ha y - gaussian c y| ≤ c*(3*a^2)/2 := by
  have f := (tendsto_const_nhds (x:=value c ha y) |>.sub (small_limit ho hc y)).abs
  have g := (((amp_limit c).pow 2).const_add (a^2) |>.const_mul 3 |>.const_mul c).div_const 2
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at g
  apply le_of_tendsto_of_tendsto f g
  filter_upwards [amp_low hc] with n hn
  rw [fromMesh,dite_eq_left hn]
  simpa [distAt] using compare_values ho hc.le hn.1 ha y y

theorem site_cost (ho : ordered ms) (hc : 0<c) (ha : Tiny a) (y z : Mark ms) :
    |(value c ha z - gaussian c z) - (value c ha y - gaussian c y)| ≤
      errCoeff c*a^2*(distAt (vec z) (vec y) 0+high (vec z) (vec y)) := by
  have f := ((tendsto_const_nhds (x:=value c ha z) |>.sub (small_limit ho hc z)).sub
    (tendsto_const_nhds (x:=value c ha y) |>.sub (small_limit ho hc y))).abs
  have g := (((amp_limit c).pow 2).const_add (a^2) |>.const_mul (errCoeff c)).mul_const
    (distAt (vec z) (vec y) 0+high (vec z) (vec y))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at g
  apply le_of_tendsto_of_tendsto f g
  filter_upwards [amp_low hc] with n hn
  rw [fromMesh,fromMesh,dite_eq_left hn,dite_eq_left hn]
  exact cost_difference ho hc.le ha hn.1 y z


end
end OddSpin.Layer
