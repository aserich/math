module
public import OddSpin.CompactWeight

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Weak convergence for moving, exponentially weighted tests -/
open Real Heat Set OneStep
variable {ι : Type} {l : Filter ι} {C c t : ℝ} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}

def diceLaw (c : ℝ) (q : Coeff) (n : ℕ) := signsLaw (stepSize (amp c n) q) n

lemma cosh_limit (hc : 0<c) (q : Coeff) :
    Tendsto (fun n => (diceLaw c q n).avg cosh) atTop (𝓝 (∫ z, cosh z ∂normal (c*q))) := by
  have he : Heat.obs 1 0 = cosh := by ext; simp [Heat.obs,tiltWeight]
  simpa only [diceLaw,signsLaw_avg,full_val,he] using normal_limit hc full q 0

lemma basis_limit (hc : 0<c) (q : Coeff) (p : Polynomial ℝ) :
    EG (basis p) ∧ Tendsto (fun n => (diceLaw c q n).avg (basis p))
      atTop (𝓝 (∫ z, basis p z ∂normal (c*q))) := by
  induction p using Polynomial.induction_on' with
  | add p r ih ig =>
    have he : basis (p+r) = fun z => basis p z + basis r z := by
      ext z; simp [basis,mul_add]
    rw [he,integral_add (ih.1.int _) (ig.1.int _)]
    simp only [Law.add]
    exact ⟨ih.1.add ig.1, ih.2.add ig.2⟩
  | monomial n a =>
    have he : basis (Polynomial.monomial n a) = fun z => a*Heat.obs 1 n z := by
      ext z; simp [basis,Heat.obs,tiltWeight]; ring
    rw [he,integral_const_mul]
    refine ⟨(eg_const _).mul (obs_eg _ _),?_⟩
    simpa only [Law.scale,diceLaw,signsLaw_avg,full_val] using
      (normal_limit hc full q n).const_mul a

lemma avg_dominate {X : Type} (P : Law X) {u v : X → ℝ}
    (h : ∀ x, |u x| ≤ v x) : |P.avg u| ≤ P.avg v := by
  rw [abs_le]
  refine ⟨?_,P.mono fun i => (abs_le.mp (h _)).2⟩
  have ha := P.mono (f:=fun x => -1*v x) (g:=u) (fun i => by
    simpa only [neg_one_mul] using (abs_le.mp (h (P.val i))).1)
  rwa [Law.scale,neg_one_mul] at ha

theorem Moving.half {r : ι → ℕ} (hr : Tendsto r l atTop)
    (hf : Moving l f g) (hg : Continuous g) (hc : 0≤C)
    (hb : ∀ᶠ i in l, ∀ x, |f i x| ≤ C*cosh x) (hb' : ∀ x, |g x| ≤ C*cosh x)
    (ht : 0<t) (q : Coeff) :
    Tendsto (fun i => (diceLaw t q (r i)).avg fun x => f i (x/2)) l
      (𝓝 (∫ z, g (z/2) ∂normal (t*q))) := by
  have hi : Integrable (fun z => g (z/2)) (normal (t*q)) := by
    apply ((egcosh.affine 0 (1/2)).int _ |>.const_mul C).mono' (by fun_prop)
    filter_upwards with z
    simpa [Real.norm_eq_abs,one_div,div_eq_mul_inv,mul_comm] using hb' (z/2)
  let Z := ∫ z, cosh z ∂normal (t*q)
  have hz : 0 ≤ Z := integral_nonneg (fun z => (cosh_pos z).le)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2*Z+2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp,hpn⟩ := hf.approximate hg hc hb hb' hδ
  have h₁ : |(∫ z, g (z/2) ∂normal (t*q)) - (∫ z, basis p z ∂normal (t*q))| ≤ δ*Z := by
    have hh := (basis_limit ht q p).1.int (t*q)
    rw [← integral_sub hi hh,show δ*Z = ∫ z, δ*cosh z ∂normal (t*q) from
      (integral_const_mul ..).symm]
    exact abs_integral_le_integral_abs.trans
      (integral_mono ((hi.sub hh).abs) ((egcosh.int _).const_mul _) hp)
  filter_upwards [hpn, ((cosh_limit ht q).comp hr).eventually
    (gt_mem_nhds (lt_add_one Z)), ((basis_limit ht q p).2.comp hr).eventually
      (Metric.ball_mem_nhds _ hδ)] with i hbi hci hpi
  let P := diceLaw t q (r i)
  have h₂ : |(P.avg fun x => f i (x/2)) - P.avg (basis p)| ≤ δ*(Z+1) := by
    rw [←Law.sub]
    exact (avg_dominate P (hbi)).trans ((Law.scale P δ cosh).trans_le
      (mul_le_mul_of_nonneg_left (le_of_lt hci) hδ.le))
  change dist (P.avg (basis p)) (∫ z, basis p z ∂normal (t*q)) < δ at hpi
  have he : ε = δ*(2*Z+2) := (div_mul_cancel₀ _ (by positivity)).symm
  rw [Real.dist_eq] at hpi ⊢
  change |(P.avg fun x => f i (x/2)) - _| < _
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at hpi ⊢
  constructor <;> linarith



lemma scale_dice (c : ℝ) (q : Coeff) (n : ℕ) (g : ℝ → ℝ) :
    ((diceLaw (4*c) q n).avg fun z => g (z/2)) = (diceLaw c q n).avg g := by
  let h := stepSize (amp c n) q
  have he : stepSize (amp (4*c) n) q = 2*h := by
    unfold h stepSize amp
    rw [mul_div_assoc,sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 from by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    norm_num
    ring
  rw [diceLaw,he,diceLaw]
  change ((signsLaw (2*h) n).avg fun z => g (z/2)) = (signsLaw h n).avg g
  clear he
  clear_value h
  induction n generalizing g with
  | zero => simp [signsLaw]
  | succ n ih =>
    rw [signsLaw_step,signsLaw_step,← ih (fun x => (signsLaw h 1).avg fun y => g (x+y))]
    apply Law.congr; intro x
    simp only [signsLaw_one]
    ring_nf

lemma half_normal (hc : 0<c) (q : Coeff) (hg : Continuous g) :
    (∫ z, g (z/2) ∂normal (4*c*q)) = ∫ z, g z ∂normal (c*q) := by
  have hq := q.property.1
  rw [←scaled_integral (by positivity : 0≤4*c*q.val) (by fun_prop : Continuous fun z : ℝ => g (z/2)),
    ←scaled_integral (by positivity : 0≤c*q.val) hg]
  rw [mul_assoc,sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 from by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  simp only [show ∀ z, 2 * √(c * q.val) * z / 2 = √(c * q.val) * z by intro; ring]

theorem Moving.gaussian {r : ι → ℕ} (hr : Tendsto r l atTop)
    (hf : Moving l f g) (hg : Continuous g) (hc : 0≤C)
    (hb : ∀ᶠ i in l, ∀ x, |f i x| ≤ C*cosh x) (hb' : ∀ x, |g x| ≤ C*cosh x)
    (ht : 0<t) (q : Coeff) :
    Tendsto (fun i => (diceLaw t q (r i)).avg (f i)) l
      (𝓝 (∫ z, g z ∂normal (t*q))) := by
  have h := hf.half hr hg hc hb hb' (show 0<4*t by positivity) q
  simp only [half_normal ht q hg,scale_dice] at h
  exact h

end
end OddSpin.Layer
