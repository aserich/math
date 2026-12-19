module
public import OddSpin.PoissonCount
public import OddSpin.SiteDifference

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Fixed sample size in the weak experiment -/
open Moment OneStep Set
variable {ms : List ℝ} {a c : ℝ} {n k : ℕ} {T : Shape}

lemma cut_dot {x y : Box forest} (hx : Cube x) (hy : Cube y) :
    |slotProd x y 0| ≤ 1 := by
  apply Replica.avg_bdd
  intro t
  rw [abs_mul]
  exact (mul_le_mul (hx.bd _ _) (hy.bd _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma profit_bound (ho : ordered ms) (ha : Tiny a) (x : Roots ms) (y : Mark ms) :
    |revenue (extend x (packet ha y))-revenue x| ≤ a^2 := by
  rw [revenue_add,add_sub_cancel_left,insert_log _ _ (levels_of_ordered ho) ha,abs_mul,
    abs_neg,abs_of_nonneg (by positivity : 0≤a^2/2)]
  have h := rest_bound ha.tail (vec_cube (posterior x)) (vec_cube y)
  have h₁ := cut_dot (vec_cube (posterior x)) (vec_cube y)
  have he := (abs_sub_abs_le_abs_sub _ _).trans h
  have hp := ha.1
  have h₂ : |dot a (vec (posterior x)) (vec y)| ≤ 2 := by nlinarith [ha.2]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤a^2/2)).trans_eq (by ring)

lemma change_bound (ho : ordered ms) (ha : Tiny a) (x y : Mark ms)
    (hk : 0<k) (ht : Good k T) :
    |addMark x sign y sign a k T| ≤ 2^k*128*a^2 := by
  have h₀ := each_bound (F:=mixed x sign y sign k) (j:=degree 0)
    zero_le_one (fun _ _ _ _ U _ => mixed_bound x y signs signs k _ _ U)
    (show smallSet k ∅ by simp [smallSet]) ht
  rw [mul_one] at h₀
  have h₁ : |quadratic x y k T| ≤ 2^k*64 := by
    simpa [degree,quadratic] using h₀.trans (cap_degree k 0)
  have h₂ := local_error x y (levels_of_ordered ho) ha hk ht
  have h₃ := (abs_sub_abs_le_abs_sub _ _).trans h₂
  have hp := ha.1
  have h₄ : 8192*a^2 ≤ 64 := by nlinarith [ha.2]
  have h₅ : |localChange x y a k T| ≤ 2^k*128 := by
    linarith [mul_le_mul_of_nonneg_left h₄ (by positivity : 0≤(2:ℝ)^k)]
  rw [localChange,abs_div,abs_of_nonneg (sq_nonneg a)] at h₅
  exact (div_le_iff₀ (by positivity : 0<a^2)).mp h₅

lemma post_bound (ho : ordered ms) (ha : Tiny a) (x : Roots ms) (y : Mark ms)
    (hk : 0<k) (ht : Good k T) :
    |moment (posterior (extend x (packet ha y))) sign k T -
      moment (posterior x) sign k T| ≤ 2^k*128*a^2 := by
  rw [posterior_add _ _ _ hk ht.1,add_sub_cancel_left]
  exact change_bound ho ha _ _ hk ht

lemma dePoisson_value (ho : ordered ms) (ha : Tiny a) (y : Mark ms)
    (hn : (intensity c a : ℝ) = n) :
    |value c ha y - revenue (copiesOf ha y n)| ≤ a^2*Real.sqrt n :=
  count_error hn (f:=fun j => revenue (copiesOf ha y j))
    (fun j => profit_bound ho ha (copiesOf ha y j) y)

lemma dePoisson_post (ho : ordered ms) (ha : Tiny a) (y : Mark ms)
    (hn : (intensity c a : ℝ) = n) (hk : 0 < k) (ht : Good k T) :
    |(∫ j, moment (posterior (copiesOf ha y j)) sign k T
      ∂ProbabilityTheory.poissonMeasure (intensity c a)) -
      moment (posterior (copiesOf ha y n)) sign k T| ≤
      2^k*128*a^2*Real.sqrt n :=
  count_error hn (fun j => post_bound ho ha (copiesOf ha y j) y hk ht)


end
end OddSpin.Layer
