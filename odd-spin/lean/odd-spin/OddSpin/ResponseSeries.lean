module
public import OddSpin.Interactions

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Uniform and mean-square versions of the expansion -/

open Set Moment
variable {ms : List ℝ} {a b r C : ℝ} {k i : ℕ} {T : Shape} {f : ℕ → ℝ}
  {v : Shape → ℝ}

def Tiny (a : ℝ) := a ∈ Ioc (0:ℝ) (1/256)

lemma Tiny.small (h : Tiny a) : a ∈ Ico (0:ℝ) (1/8) := ⟨h.1.le,by linarith [h.2]⟩
lemma Tiny.open (h : Tiny a) : a ∈ Ioo (0:ℝ) 1 := ⟨h.1,by linarith [h.2]⟩
lemma Tiny.ratio (h : Tiny a) : 64*a^2 ≤ 1/2 := by
  nlinarith [h.1,h.2]
lemma Tiny.half (h : Tiny a) : 128*a ≤ 1/2 := by linarith [h.2]

lemma geometric_bd (h : HasSum f b) (hc : 0 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hb : ∀ i, |f i| ≤ C*r^i) : |b| ≤ 2*C := by
  have hs := (hasSum_geometric_of_lt_one hr (show r < 1 by linarith)).mul_left C
  have hle := (hasSum_le (fun i => le_of_abs_le (hb i)) h hs)
  have hge := (hasSum_le (fun i => neg_le_abs (f i) |>.trans (hb i)) h.neg hs)
  have h₀ : C*(1-r)⁻¹ ≤ 2*C := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith)]
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma geometric_tail (h : HasSum f b) (hc : 0 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hb : ∀ i, |f i| ≤ C*r^i) : |b-f 0| ≤ 2*C*r := by
  rw [mul_assoc]
  exact geometric_bd (start_tail h rfl) (mul_nonneg hc hr) hr hr' fun i => by
    rw [mul_assoc,← pow_succ']; exact hb (i+1)

def scaled (x y z : Spin ms) (a : ℝ) (k : ℕ) (T : Shape) := slopeMark x y z a k T / a^2

lemma scaled_expansion (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (ht : Good k T) :
    HasSum (fun i : ℕ => (a^2)^i * term x y z k i T) (scaled x y z a k T) := by
  refine ((contrast_expand x y z hm hk ha.small ht).div_const (a^2)).congr_fun fun i => ?_
  have hp := ha.1
  unfold term; field_simp; ring

lemma cap_degree (k i : ℕ) : cap (degree i) k 0 ≤ 2^k*64*64^i := by
  refine (cap_small _ _ _).trans (le_of_eq ?_)
  rw [degree,Nat.add_zero,pow_mul,pow_succ]; ring

lemma term_u (x y z : Spin ms) (a : ℝ) (i : ℕ) (ht : Good k T) :
    |(a^2)^i * term x y z k i T| ≤ 2^k*128*(64*a^2)^i := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a^2)^i),mul_pow]
  refine (mul_le_mul_of_nonneg_left (term_bd x y z k i ht) (by positivity)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (cap_degree k i) (show 0 ≤ (a^2)^i by positivity)]

theorem scaled_tail (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (ht : Good k T) :
    |scaled x y z a k T - term x y z k 0 T| ≤ 2^k*16384*a^2 := by
  have h := geometric_tail (scaled_expansion x y z hm ha hk ht)
    (by positivity) (by positivity) ha.ratio (fun i => term_u x y z a i ht)
  rw [pow_zero,one_mul] at h
  exact h.trans_eq (by ring)

lemma scaled_pairing (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hk : 0<k)
    (hv : Test v) :
    HasSum (fun i : ℕ => (a^2)^i * pairU k v (term x y z k i))
      (pairU k v (scaled x y z a k)) := by
  obtain ⟨M,hM⟩ := hv.bd
  let g := fun i T => v T * ((a^2)^i * term x y z k i T)
  have h : HasSum (fun i => ∫ T, g i T ∂law k) (pairU k v (scaled x y z a k)) := by
    refine hasSum_integral_of_dominated_convergence (F:=g)
      (fun i _ => M*(2^k*128*(64*a^2)^i)) ?_ ?_ ?_ (integrable_const _) ?_
    · intro i; exact (hv.mul ((term_reads x y z k i).scale _).test).meas.aestronglyMeasurable
    · intro i
      filter_upwards [good_ae k] with T hT
      unfold g
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hM _) (term_u _ _ _ _ _ hT) (abs_nonneg _) ((abs_nonneg _).trans (hM T))
    · exact Eventually.of_forall fun T =>
        ((summable_geometric_of_lt_one (by positivity : 0 ≤ 64*a^2)
          (by linarith [ha.ratio])).mul_left _).mul_left _
    filter_upwards [good_ae k] with T hT using
      (scaled_expansion x y z hm ha hk hT).mul_left _
  refine h.congr_fun fun i => ?_
  rw [pairU,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun T => mul_left_comm ..)


end
end OddSpin.Layer
