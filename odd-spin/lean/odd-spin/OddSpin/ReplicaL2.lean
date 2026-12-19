module
public import OddSpin.ReplicaClip

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Replica
noncomputable section
open Set


/-! Lemma 12.2 on L², with no pointwise boundedness or choice of
representative in its hypotheses. -/
variable {u v u' v' : ℝ → ℝ} {m Q T : ℝ}

lemma PairLaw.eval_eq_of_ae {Ω : Type} [MeasurableSpace Ω] (K : PairLaw Ω) (f : Ω → ℝ)
    (hu : u =ᵐ[unit] u') (hv : v =ᵐ[unit] v') : K.eval f u v = K.eval f u' v' := by
  apply integral_congr_ae
  filter_upwards [lift_ae K.fst hu,lift_ae K.snd hv] with w hw hw'
  rw [show u (K.left w) = _ from hw,show v (K.right w) = _ from hw']

lemma replicon_limit (hm : 0 ≤ m) (hm' : m ≤ 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1)
    (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 unit) (hv₂ : MemLp v 2 unit)
    (hz : (∫ t in m..1, u t) = 0) :
    form (ref3 m Q) (ref4 m Q T) (upper m u) v =
      (1-2*Q+T)*diag.eval (fun _ => 1) (upper m u) v := by
  have ht := offset_limit hm hm' hu hu₂ hz
  have hd := diag.eval_limit (f:=fun _ => 1) measurable_const (by simp) hu hv hu₂ hv₂ ht
  have ha := law3.eval_limit (f:=ref3 m Q) ref3_meas (ref3_bdd hQ) hu hv hu₂ hv₂ ht
  have hb := law4.eval_limit (f:=ref4 m Q T) ref4_meas (ref4_bdd hQ hT) hu hv hu₂ hv₂ ht
  apply tendsto_nhds_unique ((hd.sub (ha.const_mul 4)).add (hb.const_mul 3))
  refine (hd.const_mul (1-2*Q+T)).congr' (Eventually.of_forall fun n => ?_)
  exact ((replicon hm hm' hQ hT (center_meas hu) (cut_meas hv)
    (center_bdd m u n) (cut_le v n) (centered hm' hu n)).trans
    (congrArg ((1-2*Q+T)*·) (diag_upper hm hm').symm)).symm

theorem replicon_L2 (hm : 0 ≤ m) (hm' : m ≤ 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1)
    (hu : MemLp u 2 unit) (hv : MemLp v 2 unit) (hs : ∀ᵐ s ∂unit, s ≤ m → u s = 0)
    (hz : (∫ t, u t ∂unit) = 0) :
    form (ref3 m Q) (ref4 m Q T) u v = (1-2*Q+T)*(∫ t, u t * v t ∂unit) := by
  let U := hu.aestronglyMeasurable.mk u
  let V := hv.aestronglyMeasurable.mk v
  have hU : u =ᵐ[unit] U := hu.aestronglyMeasurable.ae_eq_mk
  have hV : v =ᵐ[unit] V := hv.aestronglyMeasurable.ae_eq_mk
  have hu' : u =ᵐ[unit] upper m U := by
    filter_upwards [hU,hs] with t ht ht'
    unfold upper;split
    · exact ht
    · exact ht' (by linarith)
  have he : (∫ t in m..1, U t) = 0 := by
    have hg := diag_upper (u:=U) (v:=fun _ => 1) hm hm'
    rw [←diag.eval_eq_of_ae _ hu' (EventuallyEq.refl _ _)] at hg
    simpa [diag,PairLaw.eval,hz] using hg.symm
  have hr := replicon_limit hm hm' hQ hT hu.aestronglyMeasurable.measurable_mk
    hv.aestronglyMeasurable.measurable_mk (hu.ae_eq hU) (hv.ae_eq hV) he
  unfold form at hr ⊢
  rw [←diag.eval_eq_of_ae _ hu' hV,←law3.eval_eq_of_ae _ hu' hV,
    ←law4.eval_eq_of_ae _ hu' hV] at hr
  simpa only [diag,PairLaw.eval,one_mul,id_eq] using hr

end
end OddSpin.Replica
