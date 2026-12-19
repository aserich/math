module
public import OddSpin.TreeCompact
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Absolute continuity of an increasing change of time -/
open Clock Set Moment
open scoped ENNReal

lemma schedule (W : Warp) : Schedule W.s :=
  ⟨W.s.monotone,W.left _ le_rfl,W.right _ le_rfl⟩

lemma time_bound (W : Warp) :
    Replica.unit.map W.s.symm ≤ (↑W.K:ℝ≥0∞) • Replica.unit := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply W.inv.continuous.measurable hA,smul_apply,smul_eq_mul,
    Replica.unit,Measure.restrict_apply (W.inv.continuous.measurable hA),Measure.restrict_apply hA]
  have hs : W.s.symm ⁻¹' A ∩ Ioc 0 1 ⊆ W.s '' (A ∩ Ioc 0 1) := by
    intro t ht
    have hl : 0 < W.s.symm t :=
      ((schedule W.flip).zero.symm).trans_lt (W.s.symm.strictMono ht.2.1)
    have hr : W.s.symm t ≤ 1 :=
      (W.s.symm.monotone ht.2.2).trans_eq (schedule W.flip).one
    exact ⟨W.s.symm t,⟨ht.1,hl,hr⟩,W.s.apply_symm_apply t⟩
  apply (measure_mono hs).trans
  simpa using W.lip.hausdorffMeasure_image_le (d:=1) zero_le_one (A ∩ Ioc 0 1)

lemma integral_clock (W : Warp) {f : ℝ → ℝ} (hf : Test f) (hp : ∀ t, 0 ≤ f t) :
    (∫ t, f (W.s.symm t) ∂Replica.unit) ≤ (W.K:ℝ)*∫ t, f t ∂Replica.unit := by
  have h := integral_mono_measure (time_bound W) (Eventually.of_forall hp) ((hf.int Replica.unit).smul_measure (by norm_num))
  simpa only [integral_map W.inv.continuous.measurable.aemeasurable hf.meas.aestronglyMeasurable,
    integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul] using h

lemma fresh_clock (W : Warp) (T : Shape) (n : ℕ) {f : Shape → ℝ} (hf : Test f)
    (hp : ∀ t, 0 ≤ f t) :
    fresh n T (fun U => f (warp W.s.symm U)) ≤ (W.K:ℝ)*fresh n (warp W.s.symm T) f := by
  rw [fresh,fresh,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh : Schedule W.s.symm := schedule W.flip
  simp only [hh.add]
  exact integral_clock W (f:=fun u => f (add (warp W.s.symm T) n i u))
    (hf.comp ((add_meas _ _).comp (measurable_const.prodMk measurable_id))) fun _ => hp _

lemma tree_clock (W : Warp) (n : ℕ) {f : Shape → ℝ} (hf : Test f)
    (hp : ∀ t, 0 ≤ f t) :
    (∫ T, f (warp W.s.symm T) ∂law n) ≤ (W.K:ℝ)^n*∫ T, f T ∂law n := by
  have hh : Schedule W.s.symm := schedule W.flip
  induction n generalizing f with
  | zero => simp [law,hh.origin]
  | succ n ih =>
    rcases n with _|n
    · have hz : warp W.s.symm (add 0 0 0 0) = add 0 0 0 0 :=
        by rw [hh.add,hh.origin,hh.zero]
      simp only [law,integral_dirac,hz,zero_add,pow_one]
      exact le_mul_of_one_le_left (hp _) (by exact_mod_cast W.ge)
    have hn : 0<n+1 := Nat.succ_pos _
    obtain ⟨r,hr⟩ := hf.bd
    have ht : Test (fresh (n+1) · f) :=
      ⟨fresh_meas _ hf.meas,(n+1:ℕ)*r,fun _ => fresh_bd _ _ hr⟩
    have hv : Test (fun T => fresh (n+1) T (fun U => f (warp W.s.symm U))) :=
      ⟨fresh_meas _ (hf.meas.comp hh.meas),(n+1:ℕ)*r,fun _ => fresh_bd _ _ fun _ => hr _⟩
    have hi := ih ht (fun T => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => hp _)
    have hl := integral_mono (hv.int (law (n+1))) (((ht.comp hh.meas).int _).const_mul (W.K:ℝ))
      (fun T => fresh_clock W T _ hf hp)
    rw [integral_const_mul] at hl
    rw [grow_integral (f:=fun U => f (warp W.s.symm U)) hn (hf.meas.comp hh.meas) (fun _ => hr _),
      grow_integral hn hf.meas hr,pow_succ]
    apply (mul_le_mul_of_nonneg_left (hl.trans
      (mul_le_mul_of_nonneg_left hi W.K.coe_nonneg)) (by positivity : 0≤((↑(n+1:ℕ)):ℝ)⁻¹)).trans
    exact le_of_eq (by ring)


end
end OddSpin.Layer
