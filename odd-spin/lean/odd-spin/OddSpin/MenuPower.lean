module
public import OddSpin.PathField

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


/-! # A product of independent partners is a power, at every replica order -/
open Moment
variable {L k n : ℕ} {αs : Fin k → Type} [∀ i,Fintype (αs i)]
variable {T : Shape} {A : Team}

lemma partner_mean (v : Fin k → ℝ) : |∏ i, Real.tanh (v i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀
    (fun i _ => abs_nonneg (Real.tanh (v i))) (fun i _ => (Real.abs_tanh_lt_one _).le)

lemma partner_test (m : Fin L → ℝ) (U : (i : Fin k) → KernelTower (αs i) L)
    (D : (i : Fin k) → FinitePath (αs i) L → ℝ) (ht : Good n T) (hs : smallSet n A) :
    Layer.test (partner m U D) T A (fun _ => OneStep.sign) =
      ∏ i, Layer.test (fieldMark m (realEncode L (U i) (D i))) T A (fun _ => OneStep.sign) := by
  induction L generalizing A with
  | zero =>
    change Layer.test (polarized (∏ i, Real.tanh (D i ()))) T A _ =
      ∏ i, Layer.test (polarized (Real.tanh (D i ()))) T A _
    simp only [thermal_test _ ht hs,polarized_pol (partner_mean fun i => D i ()),
      polarized_pol (Real.abs_tanh_lt_one _).le,Finset.prod_pow]
  | succ l ih =>
    let m' : Fin l → ℝ := fun i => m i.succ
    change Layer.test (node (m 0) (lawOf (children U)
      (fun b => partner m' (knobs U b) (nextD D b)))) T A _ =
        ∏ i, Layer.test (fieldMark m
        ((U i).1.asProbability (fun a => realEncode l ((U i).2 a) (fun z => D i (a,z))))) T A _
    have hc (i : Fin k) :
        Layer.test (fieldMark m ((U i).1.asProbability (fun a => realEncode l ((U i).2 a)
          (fun z => D i (a,z))))) T A (fun _ => OneStep.sign) =
        ∏ B ∈ parts T (m 0) A, (U i).1.expect (fun a => Layer.test
          (fieldMark m' (realEncode l ((U i).2 a) (fun z => D i (a,z)))) T B (fun _ => OneStep.sign)) := by
      rw [fieldMark_pm]
      exact Finset.prod_congr rfl fun B _ => lawOf_avg _ _ _
    simp only [hc,Layer.test,kids_node,lawOf_avg]
    rw [Finset.prod_comm (s:=Finset.univ)]
    refine Finset.prod_congr rfl fun B hB => ?_
    have hb : smallSet n B := fun i hi => hs i (part_sub hB hi)
    simp only [ih _ _ _ hb]
    exact FiniteLaw.expect_pi_product _ (fun i a => Layer.test
          (fieldMark m' (realEncode l ((U i).2 a) (fun z => D i (a,z)))) T B (fun _ => OneStep.sign))

lemma ticket_read (v : control L k) (ht : Good n T) :
    moment (ticket v) OneStep.sign n T =
      ∏ i, moment (fieldMark (gridM L) (v.2.val i)) OneStep.sign n T := by
  unfold moment ticket
  rw [partner_test _ _ _ ht (fun i hi => Finset.mem_range.mp hi)]
  simp_rw [(present v).code]

lemma menu_read (M : Menu L k) (hn : 0<n) (ht : Good n T) :
    moment (route M) OneStep.sign n T =
      M.law.expect (fun a => ∏ i, moment (fieldMark (gridM L) ((M.v a).2.val i)) OneStep.sign n T) := by
  rw [moment_zero _ hn ht.1,route,kids_node,lawOf_avg]
  simp_rw [ticket_read _ ht]

lemma root_read (W : Stationary.Trial L) (hn : 0<n) (ht : Good n T) :
    moment (roots W) OneStep.sign n T =
      W.law.expect (fun a => moment (fieldMark (gridM L) (W.mark a)) OneStep.sign n T) := by
  rw [moment_zero _ hn ht.1,roots,kids_node,lawOf_avg]

lemma partners_read (W : Stationary.Trial L) (k : ℕ) (hn : 0<n) (ht : Good n T) :
    moment (route (W.partners k)) OneStep.sign n T =
      moment (roots W) OneStep.sign n T ^ k := by
  rw [root_read W hn ht,menu_read _ hn ht,Stationary.Trial.partners]
  rw [Cavity.menu_mean (g:=fun v => ∏ i,
    moment (fieldMark (gridM L) (v.2.val i)) OneStep.sign n T)]
  unfold Cavity.tuples
  rw [FiniteLaw.expect_pi_product (f:=fun _ a =>
    moment (fieldMark (gridM L) (W.mark a)) OneStep.sign n T)]
  simp

lemma partners_pow (W : Stationary.Trial L) (k : ℕ) :
    Same (path (W.partners k)).box ((row W).box ^ k) := by
  refine raw_same (path (W.partners k)).cube ((row W).cube.pow k) ?_
  intro i
  filter_upwards [good_ae (degree i)] with T ht
  change _ = (Tree.raw (row W).box (degree i) T) ^ k
  simp only [Record.box,row,path,vec,coord_raw _ _ i ht.1,partners_read W k (by unfold degree;omega) ht]


end
end OddSpin.Link
