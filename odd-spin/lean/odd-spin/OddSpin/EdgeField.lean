module
public import OddSpin.Boltzmann

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Reference cost of an incident factor

The product tower in the signed game samples an independent branch
in each slot. Disintegration at the first exponent gives the same
product of children as the joint mark in the compact game. -/

variable {L k : ℕ} {Ω : Type} [Fintype Ω] {αs : Fin k → Type} [∀ i,Fintype (αs i)]

lemma splitScore {ms : List ℝ} {m : ℝ} (hm : 0 < m) (P : FiniteLaw Ω)
    (Q : FiniteLaw (∀ i, αs i)) (x : Ω → Layer.Trial ms) (y : (∀ i, αs i) → Layer.Trial ms)
    (h : Bool × Bool → ℝ) :
    score (Layer.joint (node m (lawOf P x)) (node m (lawOf Q y))) h =
      (P.bind (fun _ => Q)).logMean m (fun w => score (Layer.joint (x w.1) (y w.2)) h) := by
  simp only [Layer.joint,Layer.link,score,kids_node,free,ite_eq_right hm.ne',Layer.norm,
    Law.raw_avg,lawOf_avg,FiniteLaw.logMean,FiniteLaw.expMoment,FiniteLaw.expect_bind]

set_option maxHeartbeats 1600000 in
lemma factor_log (β : ℝ) (e : Bool) (j : Fin (k+1)) (m : Fin L → ℝ)
    (hp : ∀ i, 0 < m i) (Z : KernelTower Ω L) (V : FinitePath Ω L → ℝ)
    (U : (i : Fin k) → KernelTower (αs i) L) (D : (i : Fin k) → FinitePath (αs i) L → ℝ) :
    OAI.DilutedSpinGlass.logMean L (FiniteLaw.spinLog (signedTable k β e)) m
      (join j (realEncode L Z V) (fun i => realEncode L (U i) (D i))) =
    score (Layer.joint (fieldMark m (realEncode L Z V)) (partner m U D))
      (Layer.increment spinCoupling (tiltSign β e)) + Real.log (Real.cosh β) := by
  induction L with
  | zero =>
    change FiniteLaw.spinLog (signedTable k β e) (join j (V ()) (fun i => D i ())) =
      score (Layer.joint (polarized (Real.tanh (V ()))) (polarized (∏ i, Real.tanh (D i ())))) _ + _
    rw [mean_log,pair_score (tiltSign_lt _ _),polarized_pol (Real.abs_tanh_lt_one _).le,
      polarized_pol (partner_mean (fun i => D i ()))]
  | succ l ih =>
    let m' : Fin l → ℝ := fun i => m i.succ
    let θ := signedTable k β e
    let g := fun z : Fin (k+1) → Hierarchy l =>
      OAI.DilutedSpinGlass.logMean l (FiniteLaw.spinLog θ) m' z
    let x := fun b : Ω => realEncode l (Z.2 b) (fun y => V (b,y))
    let v := fun i b => realEncode l ((U i).2 b) (fun y => D i (b,y))
    let P := Z.1
    let Q := fun i => (U i).1
    let C := ∑ t, |θ t|
    have hc : ∀ t, |θ t| ≤ C := fun t =>
      Finset.single_le_sum (fun u _ => abs_nonneg (θ u)) (Finset.mem_univ t)
    have hg : Continuous g ∧ ∀ z, |g z| ≤ C :=
      logMean_continuous_bound l _ (FiniteLaw.spinLog_continuous θ)
        (FiniteLaw.spinLog_bound _ hc) _ (fun i => hp i.succ)
    have hf : Continuous (fun z => Real.exp (m 0*g z)) := (continuous_const.mul hg.1).rexp
    have hb (z) : |Real.exp (m 0*g z)| ≤ Real.exp (m 0*C) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hg.2 z)) (hp 0).le)
    let w := fun b => partner m' (knobs U b) (nextD D b)
    let h := Layer.increment spinCoupling (tiltSign β e)
    have hi (a : Ω) (b : ∀ i, αs i) :
        g (join j (x a) (fun i => v i (b i))) =
          score (Layer.joint (fieldMark m' (x a)) (w b)) h + Real.log (Real.cosh β) :=
      ih m' (fun i => hp i.succ) (Z.2 a) (fun y => V (a,y)) (knobs U b) (nextD D b)
    change Real.log (∫ z, Real.exp (m 0*g z) ∂Measure.pi (fun i =>
        (join j (P.asProbability x) (fun k => (Q k).asProbability (v k)) i).toMeasure)) / m 0 =
      score (Layer.joint (fieldMark m (P.asProbability x))
        (node (m 0) (lawOf (FiniteLaw.pi Q) w))) h + _
    rw [insert_integral j P Q x v _ hf hb,fieldMark_pm]
    erw [splitScore (ms:=levels m') (hp 0) P (FiniteLaw.pi Q)
        (fun a => fieldMark m' (x a)) w h,←FiniteLaw.logMean_add _ (hp 0).ne']
    simp only [hi,FiniteLaw.logMean,FiniteLaw.expMoment,FiniteLaw.expect_bind]



lemma expr (β : ℝ) (e : Bool) (x : Hierarchy L) (hx : FiniteHierarchy L x)
    (v : control L k) :
    edgeVal L (signedTable k β) e (join v.1 x v.2.val) =
      score (Layer.joint (fieldMark (gridM L) x) (ticket v))
        (Layer.increment spinCoupling (tiltSign β e)) + Real.log (Real.cosh β) := by
  obtain ⟨_,_,Z,V,rfl⟩ := finiteHierarchy_realization _ _ hx
  have he := factor_log β e v.1 _ (gridM_pos L) Z V (present v).U (present v).D
  simp only [(present v).code] at he
  exact he

lemma coin_binary (g : Bool → ℝ) : coinMean g = (g true + g false)/2 := by
  simp [coinMean,FiniteLaw.expect,FiniteLaw.uniform]; ring

lemma average_edge (β : ℝ) (x : Hierarchy L) (hx : FiniteHierarchy L x) (v : control L k) :
    meanVal L (signedTable k β) (join v.1 x v.2.val) =
      signedLog (Layer.joint (fieldMark (gridM L) x) (ticket v))
        spinCoupling (Real.tanh β) + Real.log (Real.cosh β) := by
  rw [meanVal,coin_binary,expr β true x hx v,expr β false x hx v,signedLog,
    show Layer.increment (fun z => -spinCoupling z) (Real.tanh β) =
      Layer.increment spinCoupling (-Real.tanh β) by funext z; simp [Layer.increment]]
  simp only [tiltSign,Bool.false_eq_true,ite_true,ite_false]
  ring

lemma mean_zero {ms : List ℝ} (P Q : Law (Layer.Trial ms)) (a : ℝ) :
    signedLog (Layer.joint (node 0 P) (node 0 Q)) spinCoupling a =
    Q.avg (fun y => P.avg (fun x => signedLog (Layer.joint x y) spinCoupling a)) := by
  simp only [signedLog,Layer.joint,Layer.link,score,kids_node,free,ite_true,
    Law.raw_avg]
  simp only [div_eq_inv_mul,Law.scale,Law.add]
  rw [Law.swap P Q,Law.swap P Q]

lemma cost (β : ℝ) (ha : Tiny (Real.tanh β)) (W : Stationary.Trial L) (M : Menu L k) :
    fieldVal (signedTable k β) W.outer M =
      -(Real.tanh β^2/2) * Moment.dot (Real.tanh β) (row W).box (path M).box +
      Real.log (Real.cosh β) := by
  change _ = -(Real.tanh β^2/2) * Moment.dot (Real.tanh β) (vec (roots W)) (vec (route M)) + _
  rw [←insert_log (roots W) (route M) (levels_of_ordered (grid_ordered L)) ha,roots,route,mean_zero,
    lawOf_avg,←FiniteLaw.expect_const M.law (Real.log _),←FiniteLaw.expect_add]
  refine M.law.expect_congr fun j => ?_
  rw [Replacement.field,Replacement.unary,Replacement.site,Stationary.Trial.outer,
    FiniteLaw.integral_asProbability,lawOf_avg,←FiniteLaw.expect_const W.law (Real.log _),
    ← FiniteLaw.expect_add]
  exact W.law.expect_congr fun b => average_edge β (W.mark b) (W.small b) (M.v j)

end
end OddSpin.Link
