module
public import OnePool.StrictInstability
public import OnePool.Envelope

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}


theorem radius (p : Bias) : affinity p ^ 2 = 2 - 2*Selection.normSq p := by
  have hp : p true + p false = 1 := by simpa using p.one
  rw [af_eq,mul_pow, Real.sq_sqrt (mul_nonneg (p.nn _) (p.nn _)),Selection.normSq,
    Fintype.sum_bool]
  nlinarith [congrArg (fun z : ℝ => z^2) hp]

theorem between (p : Bias) : 0 ≤ affinity p ∧ affinity p ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))⟩

/-- Subtracting the quadratic still leaves a convex test. -/
theorem bh_test : CTest (fun p : Bias => (0 - affinity p) - Selection.normSq p) := by
  refine ⟨(continuous_const.sub af_ct).sub c_normSq.ct,?_⟩
  intro p q r a b ha hb he hr
  have hv := c_normSq.2 ha hb he hr
  have hr' := radius r
  let z := a * affinity p + b * affinity q
  have hz : z ≤ 1 := le_trans
    (add_le_add (mul_le_of_le_one_right ha (between p).2)
      (mul_le_of_le_one_right hb (between q).2)) he.le
  have hn : 0 ≤ z := add_nonneg (mul_nonneg ha (between p).1) (mul_nonneg hb (between q).1)
  have hc : z^2 ≤ a*affinity p^2 + b*affinity q^2 :=
    (convexOn_pow 2).2 (between p).1 (between q).1 ha hb he
  rw [radius,radius] at hc
  have hl : z ≤ affinity r := by
    nlinarith [show 0 ≤ affinity r from (between r).1]
  have hw := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ (2-affinity r-z) by linarith [(between r).2])
  dsimp [z] at *
  linarith

theorem bh_strict (h : Below x y) (hne : x ≠ y) : bh y < bh x := by
  have hh := h _ bh_test
  have he (u : Belief) :
      av u (fun p => 0 - affinity p - Selection.normSq p) =
      0 - bh u - av u Selection.normSq := by
    rw [av_sub (f:=fun p => 0 - affinity p) _ (continuous_const.sub af_ct) c_normSq.ct,av_sub _ continuous_const af_ct,av_const]
    rfl
  rw [he,he] at hh
  linarith [h.strict hne]
end Stability
end Codes.Density
