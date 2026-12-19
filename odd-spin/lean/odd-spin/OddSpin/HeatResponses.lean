module
public import OddSpin.WalkTests

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The spin moments for independent normal increments
Each child receives a fresh centered normal of variance c times
the height of the jump. At a cut m we use the child's partition
function raised to m, with a separate normalization for every parent.
Deterministic multiplicative constants cancel. -/
open Heat Set Real OneStep
variable {ms : List ℝ} {a c : ℝ} {n : ℕ}

def tiltHeat (L : Leaf) (m : Coeff) (v : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  Heat.H v (fun z => L.wt m z * g z) x / Heat.H v (L.wt m) x

lemma tiltHeat_spec (L : Leaf) (m : Coeff) (v : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
    Continuous (tiltHeat L m v g) ∧ ∀ x, |tiltHeat L m v g x| ≤ 1 := by
  have he (x : ℝ) : 0 < Heat.H v (L.wt m) x := H_pos _ _ (L.egwt m) (L.wt_pos _)
  have hw := (L.egwt m).mul (EG.bdd hg hb)
  refine ⟨(H_cont hw v).div (H_cont (L.egwt m) v) (fun x => (he x).ne'),fun x => ?_⟩
  rw [tiltHeat,abs_div,abs_of_pos (he x),div_le_iff₀ (he x),one_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hw.affine _ _).int 1).abs (((L.egwt m).affine _ _).int 1)
  intro z
  dsimp only
  rw [abs_mul,abs_of_pos (L.wt_pos _ _)]
  exact mul_le_of_le_one_right (L.wt_pos _ _).le (hb _)

def Rises.white (c : ℝ) (T : Shape) : {ms : List ℝ} → Rises ms → Team → ℝ → ℝ
  | _,.nil,A,x => tanh x^A.card
  | _,.push m q s,A,x =>
    ∏ U ∈ parts T m A, tiltHeat (s.run c) m (c*q) (s.white c T U) x

lemma Rises.white_spec (s : Rises ms) (c : ℝ) (T : Shape) (A : Team) :
    Continuous (s.white c T A) ∧ ∀ x, |s.white c T A x| ≤ 1 := by
  induction s generalizing A with
  | nil =>
    exact ⟨tanh_cont.pow _,fun x => by
      rw [white,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_tanh_lt_one _).le⟩
  | @push m q ms s ih =>
    have h (U : Team) := tiltHeat_spec (s.run c) m (c*q) (ih U).1 (ih U).2
    rw [show (s.push m q).white c T A = fun x =>
      ∏ U ∈ parts T m A, tiltHeat (s.run c) m (c*q) (s.white c T U) x from rfl]
    refine ⟨continuous_finsetProd _ (fun U _ => (h U).1),fun x => ?_⟩
    rw [Finset.abs_prod]
    apply le_trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (g:=fun _ => (1:ℝ))
      (fun U _ => (h U).2 _))
    simp

def Rises.centered (s : Rises ms) (c : ℝ) (b : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  price ms (s.chain (amp c n) n x (b n)) + (b n + c*s.total/2)

lemma Rises.centered_limit (s : Rises ms) (hc : 0<c) (b : ℕ → ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x,
      |s.centered c b n x - (s.run c).F x| < ε := by
  obtain ⟨C,hC⟩ := s.induction hc.le
  intro ε hε
  have hv := (amp_limit c).const_mul C
  rw [mul_zero] at hv
  filter_upwards [amp_low hc,hv.eventually (gt_mem_nhds hε)] with n hn ht x
  rw [centered,show ∀ z d u t : ℝ, z+(d+t)-u = z-(u-d-t) by intros;ring]
  exact (hC hn.1 hn.2 x (b n)).trans_lt ht

lemma Rises.centered_moving (s : Rises ms) (hc : 0<c) (b : ℕ → ℝ) :
    Moving atTop (s.centered c b) (s.run c).F := by
  intro x
  have h := (s.run c).cF.tendsto x
  have h₀ : Tendsto (fun p : ℕ × ℝ =>
      s.centered c b p.1 p.2 - (s.run c).F p.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_fst.eventually (s.centered_limit hc b ε hε)] with p hp
    rw [Real.dist_eq,sub_zero]
    exact hp _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₀.add (h.comp tendsto_snd)


end
end OddSpin.Layer
