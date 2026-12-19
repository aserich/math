module
public import OddSpin.PowerKernel

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # One-step evaluation of the edge term
The random sign is outside the logarithm. Its two evaluations agree
because each conditional spin law is itself symmetric.
-/
open Set Moment OneStep Real
variable {a m : ℝ} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {X : Base Ω S} {z : Directing}

lemma small_fan (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) : OneStep.Small a m :=
  ⟨ha.1,by linarith [ha.2],hm.1,hm.2⟩

def oneVec : Box forest := fun _ _ => 1
lemma oneVec_cube : Cube oneVec := ⟨fun _ => measurable_const,fun _ _ => le_of_eq (abs_one)⟩

theorem single_log {ms : List ℝ} (y : Spin ms) (h : Levels 0 ms) (ha : Tiny a) :
    signedLog y sign a = -(a^2/2) * dot a (vec y) oneVec := by
  refine (signedSeries y h signs ha.small).unique ?_
  refine (((dot_sum ha.open (vec_cube y) oneVec_cube).hasSum).mul_left _).congr_fun ?_
  intro i
  have he : slotProd (vec y) oneVec i = power y sign (degree i) := by
    rw [raw_slot (vec_cube y) oneVec_cube]
    apply integral_congr_ae
    filter_upwards [valid_ae _] with T ht
    rw [vec,coord_raw _ _ _ ht]
    exact mul_one _
  rw [he]
  rfl

def halfPower (a m : ℝ) (q : Child) :=
  ∫ r, edgePair m (a*r.val) 0 ∂q.toMeasure

def bond (a m : ℝ) (q : Child) := log (halfPower a m q)/m

lemma half_edge (h : OneStep.Small a m) (q : Child) : 0 < halfPower a m q := by
  have hn := int_mem (μ:=q.toMeasure) (f:=fun r : Val => edgePair m (a*r.val) 0)
    (by unfold edgePair; fun_prop) (fun r => edgePair_mem h (h.scaled (abs_le.mpr r.prop)) (by simp))
  exact lt_of_lt_of_le (by norm_num) hn.1

lemma bond_cont (h : OneStep.Small a m) : Continuous (bond a m) := by
  have hc : Continuous (fun r : Val => edgePair m (a*r.val) 0) := by
    unfold edgePair mix
    fun_prop (disch:=exact h.interior.le)
  have ht : Continuous (halfPower a m) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨_,hc⟩ : C(Val,ℝ))
  exact (ht.log fun q => (half_edge h q).ne').div_const _

lemma edge_read (h : OneStep.Small a m) (g : Realizes X z) :
    edge X 0 a m / m = ∫ q, bond a m q ∂z.toMeasure := by
  rw [edge,←integral_div,← g.law_root.map_eq,integral_map g.law_root.measurable.aemeasurable
    (bond_cont h).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [edgeLog,bond,halfPower,← (g.law_leaf w).map_eq,
    integral_map (g.law_leaf w).measurable.aemeasurable (by unfold edgePair mix;fun_prop)]
  simp only [edgePower,Tilt.zero_bias,mul_zero,g.spin]
  ring

lemma single_thermal (ht : |a| < 1) (x : Spin [1]) :
    score x (increment sign a) = log (1+a*pol x) := by
  have hp (y : Tower Bool []) : 0 < 1+a*sign (atom y) := by
    have h' : |a*sign (atom y)| < 1 := by rwa [abs_mul,abs_sign,mul_one]
    linarith [(abs_lt.mp h').1]
  rw [score,free,ite_eq_right one_ne_zero,div_one,Layer.norm]
  simp only [score,increment,one_mul,Real.exp_log (hp _),Law.add,Law.const,Law.scale]
  rfl

lemma children_thermal (ha : |a| < 1) (hm : m ∈ Ioo (0:ℝ) 1) (q : Law Val) :
    score (node m (arms q)) (increment sign a) = bond a m (toPM q) := by
  rw [score,kids_node,free,ite_eq_right hm.1.ne',Layer.norm,arms,Law.bind₂_avg,pairSign,coin_avg,
    bond,halfPower,toPM_int]
  have hw (b : Bool) (x : Val) : 0 < 1+a*(sign b*x.val) := by
    have h' : |a*(sign b*x.val)| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (spin_bd b x)).trans_lt ha
    linarith [(abs_lt.mp h').1]
  have hs (b : Bool) (x : Val) :
      exp (m * score (polarized (sign b*x.val)) (increment sign a)) =
        (1+a*(sign b*x.val))^m := by
    rw [single_thermal ha,polarized_pol (spin_bd b x),Real.rpow_def_of_pos (hw _ _),mul_comm]
  simp only [hs]
  simp only [sign,one_mul,neg_one_mul,mul_neg,←sub_eq_add_neg,edgePair,mix,add_zero,sub_zero]
  congr 2
  simp only [Law.avg,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib]
  ring



lemma score_fan (ha : |a| < 1) (hm : m ∈ Ioo (0:ℝ) 1) (P : Plan) :
    score (fan m P) (increment sign a) =
      ∫ q, bond a m q ∂(direct P).toMeasure := by
  rw [fan,score,kids_node,free,ite_eq_left rfl,Law.map_avg,direct,toPM_int,Law.map_avg]
  exact Law.congr P fun _ => children_thermal ha hm _

lemma edge_fan (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) (P : Plan) :
    -(a^2/2) * dot a (vec (fan m P)) oneVec =
      ∫ q, bond a m q ∂(direct P).toMeasure := by
  rw [←single_log _ (levels_of_ordered (ms:=[m]) ⟨hm.1,hm.2.le,trivial⟩) ha,signedLog,
    show increment (fun x => -sign x) a = increment sign (-a) by funext x;simp [increment],
    score_fan ha.abs hm,score_fan (a:=-a) (by rw [abs_neg]; exact ha.abs) hm]
  have hb : bond (-a) m = bond a m := by
    funext q
    unfold bond halfPower
    have h₀ (r : Val) : edgePair m (-a*r.val) 0 = edgePair m (a*r.val) 0 := by
      simp only [edgePair,mix,neg_mul,← sub_eq_add_neg,sub_neg_eq_add];ring
    simp_rw [h₀]
  rw [hb]
  ring

theorem edge_value (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) (g : Realizes X z) :
    edge X 0 a m / m = -(a^2/2) * dot a (symmetric m z) oneVec := by
  obtain ⟨P,hP⟩ := approximate_direct z
  have hc := small_fan ha hm
  rw [edge_read hc g]
  have ht := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,bond_cont hc⟩ : C(Child,ℝ))
  have hd := dot_limit ha (fun _ => vec_cube _) (fun _ => oneVec_cube) (sym_cube _ _)
    oneVec_cube (fan_limit hP hm) (constant_approaches _)
  exact tendsto_nhds_unique ((ht.tendsto _).comp hP) ((hd.const_mul (-(a^2/2))).congr
    (fun n => edge_fan ha hm (P n)))

end
end OddSpin.Layer
