module
public import Bethe.PairFormula
public import Bethe.IndexedPercolation

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall
namespace Direct
variable (hc : 0 < c)

/-- Independent bond percolation as a radius-zero, unoriented rule. -/
def independent : Rule 0 where
  p x := theta c (max x.1.1 0)
  measurable := by unfold theta; fun_prop
  invariant h := by rw [h.1.1]
  range x := theta_unit hc (le_max_right _ _)
  zero x h := by simp [h,theta]

theorem independent_prob (a : Net c W) (u : Tape) (i j : ℕ) :
    probability (independent hc) a u i j = theta c (a.w i j) :=
  congrArg (theta c) (max_eq_left (a.hw i j).1)

theorem independent_open (a : Net c W) (u : Tape) :
    openGraph (independent hc) a u = trim a u := by
  have he : pruned (independent hc) a u = retained a u := by
    funext i
    ext j
    rw [pruned,retained,mem_filter,mem_filter,kept,independent_prob]
    rfl
  unfold openGraph trim
  congr 1

theorem independent_pay (v : Exp c W) :
    incident (independent hc) v = charge (fun t => reward t (theta c t)) v.1 :=
  sum_congr rfl fun j _ => congrArg (reward _) (independent_prob hc _ _ _ j)

theorem independent_integrable (hf : L.FiniteMean) :
    Integrable (incident (independent hc)) (experiment L) := by
  have hm : MeasurePreserving (fun v : Exp c W => v.1) (experiment L) L.μ := measurePreserving_fst
  refine ((hm.integrable_comp_of_integrable hf).mul_const W).mono'
    (mincident (independent hc)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonpos (incident_nonpos _ _),independent_pay,charge,← sum_neg_distrib]
  refine (sum_le_card_nsmul _ _ W (fun j _ => ?_)).trans (le_of_eq (nsmul_eq_mul ..))
  let t := v.1.1.w v.1.2 j
  obtain ⟨hl,hu⟩ : 0 ≤ t ∧ t ≤ W := v.1.1.hw v.1.2 j
  change -reward t (theta c t) ≤ W
  rw [Tree.reward_theta hc hl,Tree.baseBond,log_div (by positivity) (by positivity)]
  have hh := mul_nonneg (theta_unit hc hl).1 (log_nonneg (le_add_of_nonneg_right hc.le))
  linarith only [hh,hu,log_le_sub_one_of_pos (show 0 < 1+t by positivity),
    log_nonneg (show 1 ≤ 1+t/(1+c) by exact le_add_of_nonneg_right (by positivity))]

theorem independent_gain (hb : L.Zero) :
    ∀ᵐ v ∂experiment L, vertex (independent hc) v = inverse v * log (1+c) := by
  have hz : ∀ᵐ v ∂L.tree.μ, L.tree.b v = 0 := by
    refine (ae_map_iff mdraw.aemeasurable (measurableSet_eq_fun State.mfield measurable_const)).mpr ?_
    exact (measurePreserving_fst (ν:=colors)).quasiMeasurePreserving.ae hb
  have hm : MeasurePreserving (fun v : Exp c W => v.1) (experiment L) L.μ := measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae (L.reach_ae hz)] with v hv
  obtain ⟨z,hz⟩ := hv
  have hh : ∀ j, v.1.1.Reach v.1.2 j → v.1.1.b j = 0 := hz
  have hs : total (sample v) = 0 := by
    refine (tsum_congr (g:=fun _ => (0:ℝ≥0∞)) (fun j => ?_)).trans tsum_zero
    have he : v.1.1.Reach v.1.2 j.val := by
      exact Relation.ReflTransGen.mono (fun _ _ h => (Bond.adj.mp h).1) _ _ j.property
    change ENNReal.ofReal (v.1.1.b j.val) = 0
    rw [hh _ he,ENNReal.ofReal_zero]
  have ho : observed (independent hc) v = sample v := by
    rw [observed,independent_open];rfl
  rw [vertex,hh _ Relation.ReflTransGen.refl,zero_add,ho,bonus,hs]
  simp only [ENNReal.toReal_zero,neg_zero,exp_zero,mul_one]
  rfl

theorem independent_score (hf : L.FiniteMean) (hb : L.Zero) :
    V (independent hc) L = (value L : EReal) := by
  rw [real_score _ _ (independent_integrable hc hf), integral_congr_ae (independent_gain hc hb),
    integral_mul_const,mul_comm,funext (independent_pay hc (W:=W))]
  let f := charge (c:=c) (W:=W) (fun t => reward t (theta c t))
  have he : (∫ x, f x.1 ∂experiment L) = ∫ r, f r ∂L.μ := by
    rw [experiment,integral_fun_fst f,probReal_univ,one_smul]
  rw [he]
  rfl

end Direct
end
end Bethe.Net.Bond
