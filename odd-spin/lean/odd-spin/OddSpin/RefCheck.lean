module
public import OddSpin.ResponseLimit
public import OddSpin.WeakLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Calibration at the two-plateau reference -/
open Set Moment OneStep
variable {a m v : ℝ} {k : ℕ} {T : Shape}

lemma split_product (f : ℕ → ℝ) (hf : f 1 = 0) (ht : Valid 2 T) (hm : m ≤ 1) (hne : T 0 1 ≠ m) :
    treeProduct m f 2 T = Replica.plateau m (f 2) (T 0 1) := by
  unfold treeProduct Replica.plateau
  split_ifs with h
  · have h' : ∀ i ∈ Finset.range 2, ∀ j ∈ Finset.range 2, m ≤ T i j := by
      simp only [Finset.mem_range]
      intro i hi j hj
      interval_cases i <;> interval_cases j
      · exact hm.trans_eq (ht.refl (by decide)).symm
      · exact h.le
      · exact h.le.trans_eq (ht.comm _ _)
      · exact hm.trans_eq (ht.refl (by decide)).symm
    rw [parts_single h' (by decide),Finset.prod_singleton,Finset.card_range]
  have hs : cell T m (Finset.range 2) 0 = {0} := by
    ext j
    rw [mem_cell,Finset.mem_range,Finset.mem_singleton]
    refine ⟨fun ⟨hj,hj'⟩ => ?_,?_⟩
    · interval_cases j
      · rfl
      exact (h (hj'.lt_of_ne hne.symm)).elim
    rintro rfl
    exact ⟨by decide,hm.trans_eq (ht.refl (by decide)).symm⟩
  apply Finset.prod_eq_zero (Finset.mem_image_of_mem (cell T m (Finset.range 2))
    (show 0 ∈ Finset.range 2 by decide))
  rw [hs,Finset.card_singleton,hf]

lemma normal_pair (ht : Valid 2 T) (hm : m ≤ 1) (hne : T 0 1 ≠ m) :
    treeProduct m (normalPower m v) 2 T =
    Replica.plateau m (gaussianMoment m v 1) (T 0 1) :=
  split_product _ (normalPower_odd _ _ odd_one) ht hm hne

lemma test_reference (A : Heat.Reference k) (hk : 0 < k) (ha : Tiny a) :
    ReferenceTest A domain (R A.c a) (32768*A.c*a^2) := by
  intro x hx he
  have hz := domain_pow hx k hk
  let w : Heat.Coeff := ⟨A.q^k,pow_nonneg A.hq.1.le _,
    pow_le_one₀ A.hq.1.le A.hq.2.le⟩
  have hn : Near (x^k) A.m w.val 0 := by
    filter_upwards with t
    change |(pair x t)^k - _| ≤ _
    rw [he,Heat.Reference.star]
    simp [w,Replica.plateau,apply_ite (fun r : ℝ => r^k),zero_pow hk.ne']
  have hc := (mark A.hc.le ha hz).1
  rw [raw_dist hx.1 hc]
  have hd : ∀ᵐ T ∂law 2, T 0 1 ≠ A.m.val := by
    refine ae_of_ae_map (p:=fun t => t ≠ A.m.val) two_paths.measurable.aemeasurable ?_
    rw [two_paths.map_eq]
    unfold Replica.unit
    exact Measure.ae_ne _ _
  refine le_trans (integral_mono_ae
    (((raw_test hx.1 _).sub' (raw_test hc _)).abs.int _)
    (integrable_const (32768*A.c*a^2)) ?_) (by simp)
  filter_upwards [hd,valid_ae 2,near_thermal A.hc ha hz A.hm w le_rfl hn 0] with T hT ht hf
  change |pair x (T 0 1)- Tree.raw _ (degree 0) T| ≤ _
  rw [abs_sub_comm,he,Heat.Reference.star,←A.tilt,←normal_pair ht A.hm.2.le hT]
  change |Tree.raw _ _ T-treeProduct _ (normalPower _ (A.c*A.q^k)) 2 T| ≤ _ at hf
  rw [A.cut] at hf
  apply hf.trans
  unfold allowance degree; norm_num; linarith


end
end OddSpin.Layer
