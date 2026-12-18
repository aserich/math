module
public import OnePool.Basin

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}


theorem mag_norm (x : Belief) : m₂ x 0 = 2 * av x Selection.normSq - 1 := by
  rw [← av_left,← av_const x 1,← av_sub (f:=fun p => 2 * Selection.normSq p) _ (continuous_const.mul c_normSq.ct) continuous_const]
  refine congrArg (av x) (funext fun p => ?_)
  have hp := radius p
  rw [affinity,Real.sq_sqrt (sub_nonneg.mpr (sq_le_one' (mag_bound p)))] at hp
  change mag p ^ 2 = 2 * Selection.normSq p - 1
  linarith

theorem strict_entropy (ho : Below x y) (hn : x ≠ y) : av y entropy < av x entropy := by
  rw [← (entropy_series x).tsum_eq,← (entropy_series y).tsum_eq]
  have hl : m₂ x 0 < m₂ y 0 := by
    rw [mag_norm,mag_norm]
    linarith [ho.strict hn]
  exact Summable.tsum_lt_tsum (i:=0)
    (fun i => mul_le_mul_of_nonneg_left (sub_le_sub_left (ho _ (convex_moment i)) _)
      (coeff_pos i).le)
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hl _) (coeff_pos _))
    (entropy_series _).summable (entropy_series _).summable

theorem supported {A : Type} [Fintype A] (p : Selection.Dist A) : ∃ i, 0 < p i := by
  by_contra! h
  have hw := sum_nonpos (s:=univ) (fun i _ => h i)
  rw [p.one] at hw
  norm_num at hw

theorem strict_av {A : Type} [Fintype A] (p : Selection.Dist A) {f g : A → ℝ}
    (h : ∀ i, f i < g i) : p.E f < p.E g := by
  obtain ⟨i,hi⟩ := supported p
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (p.nn _))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩

theorem strict_degradation (hl : Chan L a) (hk : Chan K b)
    (ho : Finer L K) (hn : remaining fair L ≠ remaining fair K) :
    bh (out fair K) < bh (out fair L) :=
  bh_strict (compare_out hl hk ho fair) (fun he => hn (congrArg (fun z => av z entropy) he))

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

theorem strict_sites (hl : Chan L a) (hk : Chan K b)
    (ho : Finer L K) (hn : remaining fair L ≠ remaining fair K)
    (hj : ∀ i, 0 < P.j i) (hx : 0 < bh x) :
    P.bethe (fun _ => K) x < P.bethe (fun _ => L) x := by
  refine add_lt_add_left (strict_av P.α fun i =>
    strict_entropy (compare_out (hl.both (P.repeats x (P.v i))) (hk.both (P.repeats _ _))
      (compare_right hl hk (P.repeats x (P.v i)) ho) fair) ?_) _
  have hv := (mul_lt_mul_of_pos_right (strict_degradation hl hk ho hn)
    (pow_pos (lt_of_lt_of_le hx (feed_min P hj _)) (P.v i)))
  intro h
  have hc := congrArg bh h
  rw [bh_both hl (P.repeats x _),bh_both hk (P.repeats x _),
    copies_bh (P.feed_chan x)] at hc
  exact hv.ne hc.symm

end Stability
end Codes.Density
