module
public import OddSpin.HeatResponses

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Passing tilted experiments through an arbitrary fixed finite
cascade. Both numerator and denominator may change with the walk length. -/
open Heat Set Real OneStep
variable {ms : List ℝ} {a c : ℝ} {n : ℕ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

def Rises.weightedSum (s : Rises ms) (c : ℝ) (b : ℕ → ℝ) (m q : Coeff)
    (f : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  (diceLaw c q n).avg fun z => exp (m * s.centered c b n (x+z)) * f n (x+z)

lemma Rises.sum_limit (s : Rises ms) (hc : 0<c) (b : ℕ → ℝ) (m q : Coeff)
    (hf : Moving atTop f g) (hg : Continuous g)
    (hb : ∀ n x, |f n x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    Moving atTop (s.weightedSum c b m q f)
      (Heat.H (c*q) (fun z => (s.run c).wt m z * g z)) := by
  intro t
  let L := s.run c
  let V := fun p : ℕ × ℝ => fun z : ℝ =>
    exp (m * s.centered c b p.1 (p.2+z))*f p.1 (p.2+z)
  let W := fun z : ℝ => L.wt m (t+z) * g (t+z)
  have he : EG (fun z => L.wt m z * g z) := (L.egwt m).mul (EG.bdd hg hg')
  have hw : Continuous W := (he.shift t).cont
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 t
  have ht : Moving l V W := by
    intro z
    have hu : Tendsto (fun u : (ℕ × ℝ) × ℝ => (u.1.1,u.1.2+u.2))
        (l ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (t+z)) :=
      (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).add tendsto_snd)
    exact ((Real.continuous_exp.tendsto _).comp (((s.centered_moving hc b (t+z)).comp hu).const_mul m.val)).mul ((hf _).comp hu)
  let C := exp 1*(L.wt m t+1)*2
  have hc' : 0 ≤ C := by unfold C; have := L.wt_pos m t; positivity
  have hC (x z : ℝ) (hu : L.wt m x ≤ L.wt m t+1) :
      exp 1 * L.wt m (x+z) ≤ C*cosh z := by
    have hp := cosh_pos z
    exact (mul_le_mul_of_nonneg_left ((weight_shift L m x z).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))) (exp_pos 1).le).trans_eq (by unfold C; ring)
  have hW (z : ℝ) : |W z| ≤ C*cosh z := by
    unfold W
    rw [abs_mul,abs_of_pos (L.wt_pos ..)]
    refine (mul_le_of_le_one_right (L.wt_pos ..).le (hg' _)).trans ?_
    exact (le_mul_of_one_le_left (L.wt_pos ..).le (Real.one_le_exp zero_le_one)).trans
      (hC t z (lt_add_one _).le)
  have hV : ∀ᶠ p in l, ∀ z, |V p z| ≤ C*cosh z := by
    have hu := ((L.egwt m).cont.tendsto t).eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [tendsto_fst.eventually (s.centered_limit hc b 1 zero_lt_one),
      tendsto_snd.eventually hu] with p hp hq z
    unfold V
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_right (exp_pos _).le (hb _ _)).trans (le_trans ?_ (hC p.2 z (le_of_lt hq)))
    rw [Leaf.wt,←exp_add,exp_le_exp]
    have ha := mul_le_mul_of_nonneg_left (abs_lt.mp (hp (p.2+z))).2.le m.property.1
    unfold L
    linarith only [ha,m.property.2]
  rw [H_eq (mul_nonneg hc.le q.property.1) he.cont]
  exact ht.gaussian tendsto_fst hw hc' hV hW hc q

def Rises.grab (s : Rises ms) (c : ℝ) (b : ℕ → ℝ) (m q : Coeff)
    (f : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  s.weightedSum c b m q f n x / s.weightedSum c b m q (fun _ _ => 1) n x

lemma Rises.grab_limit (s : Rises ms) (hc : 0<c) (b : ℕ → ℝ) (m q : Coeff)
    (hf : Moving atTop f g) (hg : Continuous g)
    (hb : ∀ n x, |f n x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    Moving atTop (s.grab c b m q f) (tiltHeat (s.run c) m (c*q) g) := by
  have h₀ := s.sum_limit hc b m q hf hg hb hg'
  have h₁ := s.sum_limit hc b m q (f:=fun _ _ => 1) (g:=fun _ => 1)
    (fun _ => tendsto_const_nhds) continuous_const (by simp) (by simp)
  simp only [mul_one] at h₁
  exact fun x => (h₀ x).div (h₁ x) (H_pos _ _ ((s.run c).egwt m) ((s.run c).wt_pos m)).ne'


end
end OddSpin.Layer
