module
public import OddSpin.TapeSampling
public import OddSpin.PictureWeights

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A single random array shared by every retained branch
The leaf spins are sampled only once, then used as the quenched
root. All prescribed even subword laws follow from multilinearity. -/
open Set OneStep
variable {n l : ℕ} {ms : List ℝ} {T U : Shape} {σ : ℕ → ℕ} {f : Shape → ℝ} {C : ℝ}

lemma finite_draw {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0≤w x)
    (ht : ∑ x, w x = 1) : ∃ P : Law X, ∀ f, P.avg f = ∑ x, w x*f x := by
  let S := Finset.univ.filter (fun x => 0<w x)
  have he (f : X → ℝ) : ∑ x ∈ S, w x*f x = ∑ x, w x*f x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi h => ?_
    have he := (hw i).antisymm (le_of_not_gt fun h' => h (Finset.mem_filter.mpr ⟨hi,h'⟩))
    rw [← he,zero_mul]
  have h : ∑ i ∈ S, w i = 1 := by simpa [ht] using he (fun _ => 1)
  have hn : 0 < S.card := by
    by_contra! hi
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hi)] at h
  have hs (g : X → ℝ) : ∑ i, g (S.equivFin.symm i) = ∑ y ∈ S, g y :=
    (S.equivFin.symm.sum_comp (fun y => g y.val)).trans (Finset.sum_attach _ _)
  refine ⟨⟨S.card,hn,fun i => w (S.equivFin.symm i),
    fun i => (Finset.mem_filter.mp (S.equivFin.symm i).prop).2,(hs w).trans h,
    fun i => S.equivFin.symm i⟩,fun f => ?_⟩
  exact (hs (fun x => w x*f x)).trans (he f)

def Record.spinWeights (x : Record) (ms : List ℝ) (T : Shape) (s : Sample l) :=
  retainedAvg l ms (fun U => Layer.test x.mark U (Finset.range l) (screen (fun _ _ => 1) s)) T

lemma Record.spinTest (x : Record) (ms : List ℝ) (T : Shape)
    (f : ℕ → Bool → ℝ) (l : ℕ) :
    ∑ s : Sample l, x.spinWeights ms T s * evalWord f s =
      retainedAvg l ms (fun U => Layer.test x.mark U (Finset.range l) f) T := by
  unfold spinWeights retainedAvg
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← integral_mul_const]
  rw [← integral_finsetSum _ fun s _ =>
    ((test_reads x.mark (screen (fun _ _ => 1) s) (range_small l)).int _).mul_const (evalWord f s)]
  congr 1
  apply integral_congr_ae
  filter_upwards [portion_ae l ms T] with U hu
  simp only [← screen_factor x.mark (levels_of_ordered x.grid).ok hu.1.1]
  exact expand_test x.mark (levels_of_ordered x.grid).ok hu.1.1 f le_rfl

theorem Record.spinArray (x : Record) (ms : List ℝ) (ht : Good l T) :
    ∃ P : Law (Sample l), ∀ (i : ℕ) (σ : ℕ → ℕ), (∀ j < degree i, σ j < l) →
      InjOn σ (Iio (degree i)) → P.avg (subword σ (degree i)) =
        retainedAvg (degree i) ms (Tree.raw x.box (degree i)) (pick (degree i) σ T) := by
  have hp (s : Sample l) : 0 ≤ x.spinWeights ms T s := by
    refine div_nonneg (integral_nonneg (fun _ => test_nn _ _ _ _ ?_)) (chance_pos ht ms).le
    intro i b; unfold screen; split_ifs <;> norm_num
  have hh : ∑ s : Sample l, x.spinWeights ms T s = 1 := by
    have h := x.spinTest ms T (fun _ _ => 1) l
    simp only [evalWord,Finset.prod_const_one,mul_one,test_one,retainedAvg] at h
    rw [h]; exact div_self (chance_pos ht ms).ne'
  obtain ⟨P,hP⟩ := finite_draw _ hp hh
  refine ⟨P,fun i σ hv hi => ?_⟩
  have hn : 0 < degree i := by unfold degree; omega
  rw [hP,← observe_sample hn ht hv hi ms (raw_meas x.cube _) (raw_bd x.cube _)]
  simp_rw [←eval_subword hv hi]
  rw [x.spinTest]
  unfold retainedAvg
  congr 1
  apply integral_congr_ae
  filter_upwards [portion_ae l ms T] with U hu
  rw [read_subword hu.1.1 hv hi]
  exact (coord_raw x.mark sign i (hu.1.1.pick_valid hv)).symm


end
end OddSpin.Layer
