module
public import OddSpin.Blocks
public import OddSpin.ExactTest

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A positive cylinder for any number of equal even blocks -/
open Set Moment OneStep
variable {n j k : ℕ} {m v : ℝ} {x y : Box forest}

lemma even_rectangle (hn : n = 2*j*k) (hj : 0<j) :
    ∃ b : Labels n, ∀ f : ℕ → ℝ, f 0 = 1 → (∏ i, f (width b i)) = f (2*j)^k := by
  let e : Fin n ≃ Fin k × Fin (2*j) := Fintype.equivOfCardEq (by simp [hn,mul_comm])
  let g (i : Fin k) := e.symm (i,⟨0,by omega⟩)
  have hg : Function.Injective g := fun i i' h =>
    congrArg Prod.fst (e.symm.injective h)
  let b : Labels n := fun i => g (e i).1
  have hw (i : Fin k) : width b (g i) = 2*j := by
    refine Eq.trans (b := (Finset.univ : Finset (Fin (2*j))).card)
      ?_ (by simp)
    symm
    apply Finset.card_bij (fun l _ => e.symm (i,l))
    · intro l _
      simp [b]
    · intro l _ r _ he
      exact congrArg Prod.snd (e.symm.injective he)
    · intro t ht
      refine ⟨(e t).2,Finset.mem_univ _,?_⟩
      rw [←hg (Finset.mem_filter.mp ht).2,Prod.mk.eta,e.symm_apply_apply]
  refine ⟨b,fun f hf => ?_⟩
  let I := Finset.univ.image g
  refine Eq.trans (b := ∏ i ∈ I, f (width b i)) ?_ ?_
  · symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro l _ hl
    have hz : width b l = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
        hl (Finset.mem_image.mpr ⟨(e t).1,Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩)
    rw [hz,hf]
  · unfold I
    rw [Finset.prod_image hg.injOn]
    simp [hw]

lemma block_cylinder (hj : 1≤j) (hk : 1≤k) (z : Directing) (hm : m ∈ Ioo (0:ℝ) 1)
    (hv : 0<v) (hxc : Cube x) (hyc : Cube y) (hx : Same x (symmetric m z)) {r : ℝ}
    (hy : ∀ᵐ T ∂law (degree (j*k-1)), |Tree.raw y (degree (j*k-1)) T -
      treeProduct m (normalPower m v) (degree (j*k-1)) T| ≤ r) :
    Cylinder (Tree.generate z) x y m v r j k := by
  let i := j*k-1
  have hd : degree i = 2*j*k := by
    rw [degree,show i+1=j*k by exact Nat.sub_add_cancel (Nat.mul_pos hj hk),Nat.mul_assoc]
  obtain ⟨b,hb⟩ := even_rectangle hd hj
  let E := {t : (axis forest i).Ω | x i t = block (Tree.generate z) j k ∧
    |y i t - gaussianMoment m v j ^ k| ≤ r}
  have hE : MeasurableSet E := (measurableSet_eq_fun (hxc.meas i) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp ((hyc.meas i).sub measurable_const)) measurable_const)
  have h₀ : normalPower m v 0 = 1 := by
    simpa [normalPower,Heat.obs,Z] using
      (div_self (Z_pos hm.2.le hv).ne')
  have ht : ∀ᵐ T ∂slice (degree i) m (labels b), view i T ∈ E := by
    filter_upwards [slice_ae (degree i) m (labels b), ae_restrict_of_ae hy,
      ae_restrict_of_ae (read_sym hm.2.le z i),
      ae_restrict_of_ae ((view_law i).quasiMeasurePreserving.ae (hx i))]
      with T hT h he heq
    have he' : (∫ w, treeProduct m (signedMoment w) (degree i) T ∂z.toMeasure) =
        block (Tree.generate z) j k := by
      apply integral_congr_ae
      filter_upwards with w
      rw [product_pattern hT.2 _ (signed_zero w),hb _ (signed_zero w),generate_mom,
        signedMoment,ite_eq_left (even_two_mul j)]
    rw [raw_at,he'] at he
    rw [raw_at,product_pattern hT.2 _ h₀,hb _ h₀,normalPower_even] at h
    exact ⟨heq.trans he,h⟩
  have hp := Tree.mass_pos (n:=degree i) (by unfold degree;omega) hm (labels b)
  rw [mass_eq] at hp
  have he : (axis forest i).law E ≠ 0 := by
    intro hz
    have hc : ∀ᵐ T ∂law (degree i), view i T ∉ E :=
      (view_law i).quasiMeasurePreserving.ae (p:=fun t => t ∉ E) (ae_iff.mpr (by simpa using hz))
    have hr : NeZero (slice (degree i) m (labels b)) := ⟨fun h =>
      (ENNReal.toReal_pos_iff.mp hp).1.ne' (Measure.restrict_eq_zero.mp h)⟩
    obtain ⟨T,ht',hc'⟩ := (ht.and (ae_restrict_of_ae hc)).exists
    exact hc' ht'
  refine ⟨E,he,?_,?_⟩
  · exact (ae_restrict_mem (μ:=(axis forest i).law) hE).mono fun _ h => h.1
  · exact (ae_restrict_mem (μ:=(axis forest i).law) hE).mono fun _ h => h.2



def cylinderCost (c : ℝ) (i : ℕ) := c * 2^degree i * 8192

theorem read_cylinder {a δ : ℝ} (A : Heat.Reference n) (hn : 2≤n) (ha : Tiny a)
    (hx : x ∈ domain) {m : Heat.Coeff} (hm : m.val ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ δ)
    (he : Near x m A.q δ) (z : Directing) (hp : Same (proj (forestCut m) m x) (symmetric m z))
    (hj : 1≤j) (hk : 1≤k) :
    Cylinder (Tree.generate z) (proj (forestCut m) m x) (R A.c a (x^n)) m A.v
      (err (n+1) (cylinderCost A.c (j*k-1)) a δ) j k := by
  let q : Heat.Coeff := ⟨A.q^n,pow_nonneg A.hq.1.le n,pow_le_one₀ A.hq.1.le A.hq.2.le⟩
  have hx' := domain_pow hx n (by omega)
  apply block_cylinder hj hk z hm A.hv (proj_cube _ _ hx.1) (mark A.hc.le ha hx').1 hp
  have hh : 0 ≤ (↑(n+1:ℕ)-1:ℝ)*δ := by push_cast; ring_nf; positivity
  have hs := segment_near (p:=n+1) (by omega) ⟨A.hq.1.le,A.hq.2.le⟩ hx.1 hx.1 he he
    (t:=0) ⟨le_rfl,zero_le_one⟩
  have heq : Moment.segment (x^n) (x^n) 0 = x^n := by funext i u; unfold Moment.segment; ring
  rw [Nat.add_sub_cancel,heq] at hs
  have hg := near_thermal A.hc ha hx' hm q hh hs (j*k-1)
  rw [show A.c*q.val = A.v from A.cut] at hg
  filter_upwards [hg] with T ht
  apply ht.trans
  unfold allowance err cylinderCost
  have hz : 0 ≤ A.c := A.hc.le
  nlinarith only [show 0 ≤ A.c * 2^degree (j*k-1) * ((↑(n+1:ℕ)-1:ℝ)*δ) from by
    exact mul_nonneg (by positivity) hh]

end
end OddSpin.Layer
