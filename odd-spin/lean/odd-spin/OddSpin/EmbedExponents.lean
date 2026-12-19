module
public import OddSpin.BoundedField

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


/-! # Approximating a finite list by a sublist of the uniform levels

The offset i in the rounding rule keeps repeated exponents distinct.
An exponent at one is approached from below. -/
variable {m L : ℕ} {u : Fin m → ℝ}

lemma uniformPad {v : Fin m → Fin L} (hv : StrictMono v) :
    Nonempty (Pad (levels (gridM L ∘ v)) (grid L)) := by
  have hs : (List.ofFn v).Sublist (List.ofFn (id : Fin L → Fin L)) := by
    refine List.sublist_of_subperm_of_pairwise (r:=(· < ·))
      ((List.nodup_ofFn_ofInjective hv.injective).subperm ?_)
      (List.pairwise_ofFn.mpr hv) (List.pairwise_ofFn.mpr fun _ _ h => h)
    intro i _
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have ht := hs.map (gridM L)
  rw [List.map_ofFn,List.map_ofFn,Function.comp_id] at ht
  rw [grid,levels_eq,levels_eq]
  suffices h : ∀ {xs ys : List ℝ}, xs.Sublist ys → Nonempty (Pad xs ys) from h ht
  intro xs ys h
  induction h with
  | slnil => exact ⟨.nil⟩
  | cons a _ ih => exact ih.map (.extra a)
  | cons_cons a _ ih => exact ih.map (.keep a)

lemma sorted_grid (hu : ordered (levels u)) : Monotone u ∧ ∀ i, u i ∈ Set.Ioc (0:ℝ) 1 := by
  induction m with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    have hh := ih (u:=fun i => u i.succ) hu.2.2
    have hu0 : u 0 ≤ 1 := ordered_ceiling hu
    constructor
    · intro i j
      refine Fin.cases ?_ (fun p => ?_) i
      · intro _
        refine Fin.cases (motive:=fun q => u 0 ≤ u q) le_rfl (fun q => ?_) j
        cases m with
        | zero => exact Fin.elim0 q
        | succ m => exact le_trans hu.2.1 (hh.1 (Fin.zero_le q))
      · refine Fin.cases (motive:=fun q => p.succ ≤ q → u p.succ ≤ u q)
          (fun h => (not_le_of_gt (Fin.succ_pos p) h).elim) (fun q h => hh.1 (Fin.succ_le_succ_iff.mp h)) j
    · exact Fin.cases ⟨hu.1,hu0⟩ hh.2

def indexAt (hu : ordered (levels u)) (n : ℕ) (i : Fin m) : Fin (n+m) :=
  ⟨⌊(n:ℝ)*u i⌋₊+i.val, Nat.add_lt_add_of_le_of_lt (by
    have h := Nat.floor_mono (mul_le_mul_of_nonneg_left ((sorted_grid hu).2 i).2
      (Nat.cast_nonneg (α:=ℝ) n))
    simpa using h) i.isLt⟩

lemma index_mono (hu : ordered (levels u)) (n : ℕ) : StrictMono (indexAt hu n) :=
  fun _ _ h => Nat.add_lt_add_of_le_of_lt (Nat.floor_mono (mul_le_mul_of_nonneg_left
    ((sorted_grid hu).1 h.le) (Nat.cast_nonneg n))) h

def snap (hu : ordered (levels u)) (n : ℕ) := gridM (n+m) ∘ indexAt hu n

lemma index_limit (hu : ordered (levels u)) (i : Fin m) :
    Tendsto (fun n => snap hu n i) atTop (𝓝 (u i)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+m+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (by intro n; change (n:ℝ) ≤ n+m+1; linarith [Nat.cast_nonneg (α:=ℝ) m]) tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε he
  have h0 := ((tendsto_const_nhds (x:=(m:ℝ)+1)).div_atTop h).eventually (gt_mem_nhds he)
  filter_upwards [h0] with n hn
  refine lt_of_le_of_lt ?_ hn
  have hs := (sorted_grid hu).2 i
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hs.1.le)
  have h2 := Nat.lt_floor_add_one (n * u i)
  have h3 : (i.val:ℝ) < m := by exact_mod_cast i.isLt
  have h4 : 0 ≤ (i.val:ℝ) := by positivity
  simp only [Real.dist_eq,snap,Function.comp_apply,gridM,gridExponents,Fin.val_castSucc,indexAt]
  push_cast
  rw [abs_le]
  constructor <;> field_simp <;>
    nlinarith [mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg m),mul_nonneg (Nat.cast_nonneg m) hs.1.le]



def remap : {l : ℕ} → (u v : Fin l → ℝ) → Layer.Trial (levels u) → Layer.Trial (levels v)
  | 0,_,_,x => x
  | l+1,u,v,x => node (v 0)
    ((kids (ms:=levels (fun i : Fin l => u i.succ)++[1]) x).map
      (remap (fun i => u i.succ) (fun i => v i.succ)))

lemma remap_read {n : ℕ} {T : Shape} {A : Team} (u v : Fin m → ℝ) (x : Layer.Trial (levels u))
    (hs : smallSet n A)
    (h : ∀ i, ∀ j < n, ∀ k < n, v i ≤ T j k ↔ u i ≤ T j k) :
    readout (remap u v x) T A = readout x T A := by
  induction m generalizing A with
  | zero => rfl
  | succ l ih =>
    let u' : Fin l → ℝ := fun i => u i.succ
    let v' : Fin l → ℝ := fun i => v i.succ
    change Layer.Spin (u 0::(levels u'++[1])) at x
    let P := kids (ms:=levels u'++[1]) x
    change readout (node (v 0) (P.map (remap u' v'))) T A =
      readout (ms:=u 0::(levels u'++[1])) x T A
    erw [read_node,read_node,kids_node,cell_level (u:=u 0) (U:=T)
      (fun i hi j hj => h 0 i (hs i hi) j (hs j hj))]
    refine Finset.prod_congr rfl fun B hB => ?_
    rw [Law.map_avg]
    exact Law.congr P fun i => ih u' v' _ (hs.sub (fun _ hi => part_sub hB hi)) (fun j => h j.succ)

def reshape (u v : Fin m → ℝ) (x : Mark (levels u)) : Mark (levels v) :=
  node 0 ((kids (ms:=levels u++[1]) x).map (remap u v))

def snapped (hu : ordered (levels u)) (x : Mark (levels u)) (n : ℕ) : Mark (grid (n+m)) :=
  (uniformPad (index_mono hu n)).some.refine (reshape u (snap hu n) x)

lemma snap_read {n : ℕ} (hu : ordered (levels u)) (x : Mark (levels u)) (hn : 0<n) :
    ∀ᵐ T ∂Tree.law n, ∀ᶠ l in atTop, moment (snapped hu x l) OneStep.sign n T =
      moment x OneStep.sign n T := by
  have he : ∀ᵐ T ∂Tree.law n, ∀ i, ∀ j < n, ∀ k < n, j ≠ k → T j k ≠ u i := by
    simp only [ae_all_iff]
    exact fun i _ hj _ hk h => split_ne _ hj hk h
  filter_upwards [valid_ae n,he] with T ht ha
  have hh : ∀ᶠ l in atTop, ∀ i, ∀ j < n, ∀ k < n,
      snap hu l i ≤ T j k ↔ u i ≤ T j k := by
    refine eventually_all.mpr fun i => ?_
    simp only [← Finset.mem_range]
    refine (eventually_all_finite (Finset.range n).finite_toSet).mpr fun j hj => (eventually_all_finite (Finset.range n).finite_toSet).mpr fun k hk => ?_
    replace hj : j < n := Finset.mem_range.mp hj
    replace hk : k < n := Finset.mem_range.mp hk
    by_cases h : j=k
    · subst k
      exact Eventually.of_forall fun l => by rw [ht.refl hj]; exact iff_of_true (grid_top _ _) ((sorted_grid hu).2 i).2
    rcases (ha i j hj k hk h).lt_or_gt with h'|h'
    · exact ((index_limit hu i).eventually (lt_mem_nhds h')).mono fun _ hl =>
        iff_of_false (not_le.mpr hl) (not_le.mpr h')
    · exact ((index_limit hu i).eventually (gt_mem_nhds h')).mono fun _ hl =>
        iff_of_true hl.le h'.le
  filter_upwards [hh] with l hl
  have hp := ((uniformPad (index_mono hu l)).some.keep 0).check ht
    (reshape u (snap hu l) x) (levels_of_ordered (grid_ordered _)) (range_small _) (fun _ => OneStep.sign)
  refine hp.trans ?_
  change moment (reshape u (snap hu l) x) OneStep.sign n T = _
  rw [moment_zero _ hn ht,moment_zero _ hn ht,reshape,kids_node,Law.map_avg]
  exact Law.congr _ fun _ => remap_read _ _ _ (range_small _) hl

end
end OddSpin.Link
