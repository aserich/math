module
public import OddSpin.TestNorm

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The local comparison for two weak experiments -/

open Moment OneStep Set
variable {ms : List ℝ} {k : ℕ} {T : Shape}
  {v : Shape → ℝ} {a b δ : ℝ}

def localChange (x y : Spin ms) (a : ℝ) (k : ℕ) (T : Shape) :=
  addMark x sign y sign a k T / a^2

def quadratic (x y : Spin ms) (k : ℕ) := coef (mixed x sign y sign k) 2 k ∅

lemma local_known (x y : Spin ms) (a : ℝ) (k : ℕ) : Reads k ms (localChange x y a k) := by
  intro T U he
  have h₀ := moment_reads x sign k T U he
  have h₁ (u : Tower (Bool × Bool) ms) :
      moment u (fun b => sign b.1) k T = moment u (fun b => sign b.1) k U :=
    moment_reads _ _ _ T U he
  simp only [localChange,addMark,response,h₀,h₁]

lemma quad_known (x y : Spin ms) (k : ℕ) : Reads k ms (quadratic x y k) :=
  (Known.coef (F:=mixed x sign y sign k) (obs_known _ _ _) 2) k ∅ (by simp [smallSet])

lemma local_error (x y : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (ht : Good k T) :
    |localChange x y a k T - quadratic x y k T| ≤ 2^k*8192*a^2 := by
  have hp := ha.1
  let f := fun i : ℕ => (a^2)^i * coef (mixed x sign y sign k) (degree i) k ∅ T
  have h₁ : HasSum f (localChange x y a k T) := by
    refine ((signed_mixed x y hm signs signs hk ha.small ht).div_const (a^2)).congr_fun
      fun i => ?_
    unfold f degree; field_simp; ring
  have h₂ (i : ℕ) : |f i| ≤ 2^k*64*(64*a^2)^i := by
    unfold f; rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a^2)^i),mul_pow]
    have h₃ := each_bound (F:=mixed x sign y sign k) (j:=degree i)
      zero_le_one (fun _ _ _ _ U _ => mixed_bound x y signs signs k _ _ U)
      (show smallSet k ∅ by simp [smallSet]) ht
    rw [mul_one] at h₃
    exact (mul_le_mul_of_nonneg_left (h₃.trans (cap_degree k i))
      (by positivity : 0 ≤ (a^2)^i)).trans_eq (by ring)
  have h := geometric_tail h₁ (by positivity) (by positivity) ha.ratio h₂
  simpa [f,quadratic,degree,show (2:ℝ)* (2^k*64)*(64*a^2) = 2^k*8192*a^2 by ring] using h

lemma local_quad (x y : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (hv : Test v) :
    |pairU k v (localChange x y a k) - pairU k v (quadratic x y k)| ≤
      2^k*8192*a^2 * radius k v := by
  have h₁ := (hv.mul (local_known x y a k).test).int (law k)
  have h₂ := (hv.mul (quad_known x y k).test).int (law k)
  rw [pairU,pairU,← integral_sub h₁ h₂,radius,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((h₁.sub h₂).abs) ((hv.abs.int _).const_mul _) ?_)
  filter_upwards [good_ae k] with T ht
  rw [← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (local_error x y hm ha hk ht) (abs_nonneg _)

lemma quad_difference (x y z : Spin ms) (hm : Levels 0 ms) (hk : 0<k)
    (hv : Test v) (hw : ∀ T, |v T| ≤ 1) (hδ : 0 ≤ δ) :
    |pairU k v (quadratic x z k) - pairU k v (quadratic x y k)| ≤
      2^k*64 * (δ*radius k v + overflow δ (Moment.pair (vec z)) (Moment.pair (vec y))) := by
  have h₁ := (hv.mul (quad_known x z k).test).int (law k)
  have h₂ := (hv.mul (quad_known x y k).test).int (law k)
  have hq : pairU k v (quadratic x z k) - pairU k v (quadratic x y k) =
      pairU k v (term x y z k 0) := by
    rw [pairU,pairU,← integral_sub h₁ h₂]
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    dsimp only
    unfold term contrast
    rw [← mul_sub,coef_sub (F:=mixed x sign z sign k) (G:=mixed x sign y sign k)
      (obs_known _ _ _) (obs_known _ _ _) (by simp [smallSet])]
    rfl
  rw [hq]
  have hr := ov_nn δ (Moment.pair (vec z)) (Moment.pair (vec y))
  refine (still_bound (j:=degree 0) (contrast_known x y z k) hδ hr ?_
    hk (show smallSet k ∅ by simp [smallSet]) hv hw).trans ?_
  · intro n A hs hi g hg hg'
    exact test_dist x y z hm.ok k hs (by simpa [degree] using hi) hg hg'
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg hδ (rad_nn k v)) hr)
  simpa using cap_degree k 0

theorem local_replace (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hb : Tiny b)
    (hk : 0<k) (hv : Test v) (hw : ∀ T, |v T| ≤ 1) (hδ : 0 ≤ δ) :
    |pairU k v (localChange x z a k) - pairU k v (localChange x y b k)| ≤
      2^k*8192*(a^2+b^2)*radius k v +
      2^k*64*(δ*radius k v + overflow δ (Moment.pair (vec z)) (Moment.pair (vec y))) := by
  have hr := local_quad x z hm ha hk hv
  have hs := local_quad x y hm hb hk hv
  have hd := quad_difference x y z hm hk hv hw hδ
  rw [abs_le] at *
  constructor <;> linarith


end
end OddSpin.Layer
