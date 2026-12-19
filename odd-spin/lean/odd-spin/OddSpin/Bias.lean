module
public import OddSpin.WalkSite

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Realizing a binary magnetization and controlling the rescaling -/
open Real Heat Set OneStep
variable {r m a h t : ℝ} {ms : List ℝ}

lemma exists_pol (r : ℝ) (hr : |r|≤1) : ∃ x : Spin [1], pol x = r := by
  rcases (abs_le.mp hr).1.eq_or_lt with he|h₁
  · exact ⟨fixed true [1],by rw [pol,mean_fixed,sign,he]⟩
  rcases (abs_le.mp hr).2.eq_or_lt with he|h₂
  · exact ⟨fixed false [1],by rw [pol,mean_fixed,sign,he]⟩
  let w : Weight := ⟨1+r,1-r,by linarith,by linarith⟩
  refine ⟨thermal w,?_⟩
  rw [pol,mean,thermal_avg]
  simp only [mean,atom_leaf,sign,w]
  rw [show 1+r+(1-r)=2 by ring]
  ring

def polarized (r : ℝ) : Spin [1] :=
  if hr : |r|≤1 then (exists_pol r hr).choose else fixed false [1]

lemma polarized_pol (hr : |r|≤1) : pol (polarized r) = r := by
  rw [polarized,dite_eq_left hr]; exact (exists_pol _ hr).choose_spec

def constantSpin : (ms : List ℝ) → ℝ → Trial ms
  | [],r => polarized r
  | m::ms,r => node m (Law.point (constantSpin ms r))

lemma constant_mean (ms : List ℝ) (hr : |r|≤1) :
    mean (constantSpin ms r) sign = r := by
  induction ms with
  | nil => exact polarized_pol hr
  | cons m ms ih => rw [constantSpin,mean,kids_node,Law.point_avg,ih]

def twice (x : Spin ms) (t : ℝ) := moment x sign 2 (duo t)

lemma twice_node (x : Spin (m::ms)) (hm : Allowed (m::ms)) (t : ℝ) :
    twice x t = if m≤t then (kids x).avg (fun y => twice y t) else (mean x sign)^2 :=
  two_node x sign hm t

lemma constant_twice (hm : Allowed (ms++[1])) (hr : |r|≤1) (ht : t<1) :
    twice (constantSpin ms r) t = r^2 := by
  induction ms with
  | nil =>
    rw [constantSpin,twice_node _ hm,ite_eq_right ht.not_ge]
    rw [show mean (polarized r) sign=r from polarized_pol hr]
  | cons m ms ih =>
    rw [twice_node _ hm,constant_mean _ hr,constantSpin,kids_node,Law.point_avg,ih hm.tail]
    simp

lemma tanh_gain (hh : 0 ≤ h) : tanh h ≤ h := by
  have e := along tanh_deriv zero_le_one (x:=0) (y:=h)
    (fun z _ => by rw [abs_of_nonneg (tanh_curv _)]; linarith [sq_nonneg (tanh z)])
    h right_mem_uIcc
  simpa [abs_of_nonneg (tanh_nonneg hh), abs_of_nonneg hh] using e

lemma tanh_error (hh : 0 ≤ h) : h - tanh h ≤ h^3 := by
  have hd (x : ℝ) : HasDerivAt (fun z => z-tanh z) (tanh x^2) x := by
    convert (hasDerivAt_id' x).sub (tanh_deriv x) using 1; ring
  have h₀ (z) (hz : z ∈ uIcc 0 h) : |tanh z^2| ≤ h^2 := by
    rw [uIcc_of_le hh] at hz
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (tanh_nonneg hz.1) ((tanh_gain hz.1).trans hz.2) _
  have e := along hd (sq_nonneg _) h₀ h right_mem_uIcc
  simpa [abs_of_nonneg hh,abs_of_nonneg (sub_nonneg.mpr (tanh_gain hh)),pow_succ]
    using e

def smallPol (a h : ℝ) := tanh h/a

lemma smallPol_abs (ha : Tiny a) (hh : h ∈ Icc (0:ℝ) a) : |smallPol a h| ≤ 1 := by
  rw [smallPol,abs_div,abs_of_nonneg (tanh_nonneg hh.1),abs_of_pos ha.1,
    div_le_iff₀ ha.1,one_mul]
  exact (tanh_gain hh.1).trans hh.2

lemma smallPol_gap (ha : Tiny a) (q : Coeff) :
    |smallPol a (stepSize a q)^2 - q.val| ≤ 2*a^2 := by
  let h := stepSize a q
  have hh : h ∈ Icc (0:ℝ) a := stepSize_small ha q
  have hb := tanh_gain hh.1
  have hn := tanh_nonneg hh.1
  have he := mul_le_mul (tanh_error hh.1) (show h+tanh h≤2*a by linarith [hh.2])
    (add_nonneg hh.1 hn) (pow_nonneg hh.1 3)
  have h₀ := ha.1
  rw [smallPol,div_pow,div_sub' (by positivity : a^2 ≠ 0)]
  rw [abs_div,abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by positivity),abs_le]
  have eq : h^2 = a^2*q.val := stepSize_sq a q
  have hh₁ := pow_le_pow_left₀ hn hb 2
  have hh₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1 hh.2 3)
    (by positivity : 0≤2*a)
  change -(2*a^2*a^2) ≤ tanh h^2 - _ ∧ tanh h^2 - _ ≤ _
  constructor <;> nlinarith [pow_nonneg h₀.le 4]


end
end OddSpin.Layer
