module
public import OddSpin.FiniteSupport
public import OddSpin.ArrayLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Reading off a symmetric one-level law on a partition cylinder -/
open Set Moment OneStep
variable {n : ℕ} {m : ℝ} {T : Shape} {b : Labels n}

lemma product_pattern (h : Pattern n m (labels b) T) (f : ℕ → ℝ) (hf : f 0 = 1) :
    treeProduct m f n T = ∏ j, f (width b j) := by
  let V (j : Fin n) : Team :=
    (Finset.univ.filter (fun i => b i = j)).image Fin.val
  have he (i : Fin n) : cell T m (Finset.range n) i.val = V (b i) := by
    ext j
    rw [mem_cell,Finset.mem_range]
    refine ⟨fun ⟨hj,hj'⟩ => ?_,fun hj => ?_⟩
    · have h' := (h i i.isLt j hj).mp hj'
      refine Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      exact Fin.ext (by simpa only [labels,dite_eq_left hj,dite_eq_left i.isLt] using h'.symm)
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      refine ⟨k.isLt,(h i i.isLt k k.isLt).mpr ?_⟩
      simp only [labels_eq,(Finset.mem_filter.mp hk).2]
  let I := Finset.univ.image b
  have hP : parts T m (Finset.range n) = I.image V := by
    ext A
    rw [parts,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      let u : Fin n := ⟨i,Finset.mem_range.mp hi⟩
      exact ⟨b u,Finset.mem_image_of_mem b (Finset.mem_univ u),(he u).symm⟩
    rintro ⟨j,hj,rfl⟩
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i.val,Finset.mem_range.mpr i.isLt,he i⟩
  have hi : Set.InjOn V I := by
    intro j hj k _ he'
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hj
    have hl : i.val ∈ V k := he' ▸ (show i.val ∈ V (b i) by simp [V]; exact ⟨i,rfl,rfl⟩)
    obtain ⟨l,hl,heq⟩ := Finset.mem_image.mp hl
    rw [←Fin.ext heq]
    exact (Finset.mem_filter.mp hl).2
  rw [treeProduct,hP,Finset.prod_image hi]
  refine Eq.trans (b := ∏ j ∈ I, f (width b j)) ?_ ?_
  · apply Finset.prod_congr rfl
    intro j _
    rw [show (V j).card = width b j from Finset.card_image_of_injective _ Fin.val_injective]
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro j _ hj
  rw [show width b j = 0 by
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i h' => hj
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,(Finset.mem_filter.mp h').2⟩),hf]

open Classical in
def signedMoment (y : Child) (k : ℕ) := if Even k then scalar k y else 0

@[simp] lemma signed_zero (y : Child) : signedMoment y 0 = 1 := by simp [signedMoment,scalar]
@[simp] lemma signed_one (y : Child) : signedMoment y 1 = 0 := by simp [signedMoment]

open Classical in
lemma sym_integral (z : Directing) (h : Pattern n m (labels b) T) :
    (∫ y, treeProduct m (signedMoment y) n T ∂z.toMeasure) =
      if evenBlocks b then Tree.mixed b z else 0 := by
  simp_rw [fun y => product_pattern h _ (signed_zero y)]
  split_ifs with he
  · exact integral_congr_ae (Eventually.of_forall fun y =>
      Finset.prod_congr rfl fun j _ => ite_eq_left (he j))
  unfold evenBlocks at he
  push Not at he
  obtain ⟨j,hj⟩ := he
  have h0 (y : Child) : ∏ i, signedMoment y (width b i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (Nat.not_even_iff_odd.mpr hj))
  simp_rw [h0,integral_zero]



lemma read_sym (hm : m ≤ 1) (z : Directing) (i : ℕ) :
    ∀ᵐ T ∂law (degree i), Tree.raw (symmetric m z) (degree i) T =
      ∫ y, treeProduct m (signedMoment y) (degree i) T ∂z.toMeasure := by
  rw [raw_at]
  cases i with
  | zero =>
    have hd : ∀ᵐ T ∂law 2, T 0 1 ≠ m := by
      refine ae_of_ae_map (p:=fun t => t ≠ m) two_paths.measurable.aemeasurable ?_
      rw [two_paths.map_eq]
      unfold Replica.unit
      exact Measure.ae_ne _ _
    change ∀ᵐ T ∂law 2, Replica.plateau m (block (generate z) 1 1) (T 0 1) =
      ∫ y, treeProduct m (signedMoment y) 2 T ∂z.toMeasure
    filter_upwards [hd,valid_ae 2] with T hn ht
    simp_rw [fun y => split_product _ (signed_one y) ht hm hn]
    by_cases h : m < T 0 1
    · simp [Replica.plateau,h,block,generate_mom,signedMoment]
      rfl
    · simp [Replica.plateau,h]
  | succ i =>
    filter_upwards [valid_ae _] with T ht
    exact (sym_integral z (ht.pattern hm)).symm

lemma block_range (z : Directing) : block (generate z) 1 1 ∈ Icc (0:ℝ) 1 := by
  constructor
  · apply integral_nonneg
    intro w
    change (0:ℝ) ≤ mom (Tree.generate z) 1 w ^ 1
    rw [pow_one,mom]
    exact integral_nonneg fun _ => Even.pow_nonneg (even_two_mul _) _
  · refine (integral_mono (block_int _ _ _) (integrable_const 1) ?_).trans (by simp)
    exact fun w => by rw [pow_one]; exact (abs_le.mp (mom_bound _ _ _)).2

lemma sym_cube (m : ℝ) (z : Directing) : Cube (symmetric m z) := by
  classical
  constructor
  · intro i
    cases i with
    | zero =>
      change Measurable (Replica.plateau _ _)
      unfold Replica.plateau
      exact measurable_const.ite measurableSet_Ioi measurable_const
    | succ i =>
      exact (measurable_of_finite (fun b => if evenBlocks b then Tree.mixed b z else 0)).comp
        (code_meas _ _)
  · intro i
    cases i with
    | zero =>
      intro t
      change |Replica.plateau m (block (generate z) 1 1) t| ≤ 1
      unfold Replica.plateau
      split
      · rw [abs_of_nonneg (block_range z).1]; exact (block_range z).2
      · simp
    | succ i =>
      intro T
      simp only [symmetric]
      split
      · rw [Tree.mixed,← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans (by simp)
        filter_upwards with y
        rw [Real.norm_eq_abs,monomial,Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => scalar_le _ y)
      · simp

lemma sym_cont {z : Directing} {v : ℕ → Directing} (ht : Tendsto v atTop (𝓝 z)) (m : ℝ) :
    Approaches (fun n => symmetric m (v n)) (symmetric m z) := by
  intro i
  apply ae_approach (fun n => sym_cube _ _) (sym_cube _ _)
  filter_upwards with t
  cases i with
  | zero =>
    change Tendsto (fun n => Replica.plateau m (block (generate (v n)) 1 1) t) _
      (𝓝 (Replica.plateau m (block (generate z) 1 1) t))
    simp only [←pair_mixed,Replica.plateau]
    split_ifs
    · exact ((mixed_cont _).tendsto _).comp ht
    exact tendsto_const_nhds
  | succ i =>
    simp only [symmetric]
    split_ifs
    · exact ((mixed_cont _).tendsto _).comp ht
    exact tendsto_const_nhds

end
end OddSpin.Layer
