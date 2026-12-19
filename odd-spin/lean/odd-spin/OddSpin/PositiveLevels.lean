module
public import OddSpin.FinitePrefix
public import OddSpin.HeatParam

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Moving the quenched root to a positive first exponent

The convention with no private root draw uses only positive
exponents and a mark of the corresponding number of uniforms.
The extra draw at exponent zero in the paper does not change the
infimum. The limit at zero is taken at each fixed Poisson count.
-/
open Real
variable {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {n k p : ℕ} {a b : ℝ}

lemma log_moment_zero {f : A → ℝ} (hf : Measurable f) {l r : ℝ}
    (hb : ∀ w, f w ∈ Icc l r) :
    Tendsto (fun t : ℝ => log (∫ w, exp (t*f w) ∂μ) / t) (𝓝[>] 0) (𝓝 (∫ w, f w ∂μ)) := by
  let C := |l|+|r|
  have hC : 0 ≤ C := by unfold C; positivity
  have ha (w) : |f w| ≤ C := by
    unfold C
    rw [abs_le]
    constructor <;> linarith [(hb w).1,(hb w).2,abs_nonneg l,abs_nonneg r,neg_abs_le l,le_abs_self r]
  let F (t : ℝ) (w : A) := exp (t*f w)
  let G (t : ℝ) (w : A) := exp (t*f w)*f w
  have bound (w) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : ‖G t w‖ ≤ exp C*C := by
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    refine mul_le_mul (exp_le_exp.mpr ?_) (ha w) (abs_nonneg _) (exp_pos _).le
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_lt.mpr ht).le).trans (ha w)
  have he : (∫ w, F 0 w ∂μ) = 1 := by simp [F]
  have hi : Integrable (F 0) μ := by simp [F]
  have hd (w) (t : ℝ) : HasDerivAt (fun s => F s w) (G t w) t := by
    simpa [F,G] using ((hasDerivAt_id' t).mul_const (f w)).exp
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (μ:=μ) (bound:=fun _ => exp C*C)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => (hf.const_mul t).exp.aestronglyMeasurable)
    hi (((hf.const_mul 0).exp.mul hf).aestronglyMeasurable)
    (Eventually.of_forall bound) (integrable_const _) (Eventually.of_forall fun w t _ => hd w t)).2
  have hl := hh.log (by simp [he])
  have hg : G 0 = f := by funext w;simp [G]
  rw [hg,he,div_one,hasDerivAt_iff_tendsto_slope] at hl
  have hd' := hl.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  exact hd'.congr (fun t => by rw [slope_def_field,he,log_one,sub_zero,sub_zero])



/-- The order parameter with r positive levels is a function of
exactly r independent uniforms. There is no zeroth seed. -/
structure PositiveTrial where
  levels : List ℝ
  nonempty : levels ≠ []
  ordered : (0 :: (levels ++ [1])).Pairwise (· < ·)
  spin : (Fin levels.length → U) → ℝ
  measurable : Measurable spin
  bound : ∀ z, |spin z| ≤ 1

def PositiveTrial.trial (X : PositiveTrial) : Trial where
  levels := X.levels
  ordered := X.ordered
  spin u := X.spin (fun i => u (i.val+1))
  measurable := X.measurable.comp (show Measurable
    (fun u : ℕ → U => fun i : Fin X.levels.length => u (i.val+1)) from
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  bound _ := X.bound _

def admissible (X : FiniteTrial) (t : ℝ) :=
  (0::t::(X.levels ++ [1])).Pairwise (· < ·)

lemma admissible_eventually (X : FiniteTrial) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, admissible X t := by
  obtain ⟨hl,ho⟩ := List.pairwise_cons.mp X.ordered
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ X.levels ++ [1], t < v := by
    refine (eventually_all_finite (p:=fun v t => t < v) (X.levels ++ [1]).toFinset.finite_toSet).mpr ?_ |>.mono ?_
    · intro v hv
      have hh := hl v (by simpa only [Finset.mem_coe,List.mem_toFinset] using hv)
      exact (eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds
    · intro t h v hv
      exact h v (by simpa only [Finset.mem_coe,List.mem_toFinset] using hv)
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  exact List.pairwise_cons.mpr
    ⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h.symm ▸ ht') (hl v),
      List.pairwise_cons.mpr ⟨ht,ho⟩⟩

open scoped Classical in
def promote (X : FiniteTrial) (t : ℝ) : PositiveTrial :=
  if h : admissible X t then ⟨t::X.levels,List.cons_ne_nil _ _,h,X.spin,X.measurable,X.bound⟩
  else ⟨[1/2],by simp,by norm_num,fun _ => 0,measurable_const,fun _ => by simp⟩

def tailSeq {B : Type} (z : ℕ → B) : ℕ → B := fun i => z (i+1)

lemma promoted_product (X : FiniteTrial) {t : ℝ} (ht : admissible X t) (u : ℕ → Block k) :
    product (promote X t).trial u = product X.trial (tailSeq u) := by
  rw [promote,dite_eq_left ht]
  rfl

variable [Zero A]

lemma shift_cascade (X : FiniteTrial) (μ : Measure A) [IsProbabilityMeasure μ]
    {g : (ℕ → A) → ℝ} (hg : Measurable g)
    {l r : ℝ} (hb : ∀ z, g z ∈ Icc l r) :
    Tendsto (fun t => cascade (t::X.levels) μ (fun z => g (tailSeq z)))
      (𝓝[>] 0) (𝓝 (cascade X.levels μ g)) := by
  have hp := fun m (hm : m ∈ X.levels) =>
    (List.pairwise_cons.mp X.ordered).1 m (List.mem_append_left _ hm)
  let f (u) := roll μ X.levels (fun z => g (join u z))
  have hf : Measurable f := roll_meas μ _ (g:=fun u z => g (join u z))
    (hg.comp (measurable_join measurable_fst measurable_snd))
  have hi (u) : f u ∈ Icc l r :=
    roll_mem μ hp (hg.comp (by fun_prop)) (fun _ => hb _)
  apply (log_moment_zero (μ:=μ) hf hi).congr
  intro t
  simp only [cascade,roll,show ∀ u z, tailSeq (join (A:=A) u z) = z from fun _ _ => rfl]
  rw [integral_const,probReal_univ,one_smul]


lemma promoted_levels (X : FiniteTrial) {t : ℝ} (ht : admissible X t) :
    (promote X t).trial.levels = t::X.levels := by
  rw [promote,dite_eq_left ht]
  rfl

lemma promote_bond (X : FiniteTrial) (p : ℕ) {e : ℝ} (he : |e| ≤ 1) (ha : Tiny a) :
    Tendsto (fun t => bond (promote X t).trial p a e) (𝓝[>] 0) (𝓝 (bond X.trial p a e)) := by
  have hh := small_fan ha (m:=1/2) (by constructor <;> norm_num)
  let g (u : ℕ → Block p) := log (1+e*a*product X.trial u)
  have hg : Measurable g := by unfold g;fun_prop
  refine (shift_cascade X (uniform p) hg (fun w => log_mem (by norm_num : (0:ℝ)<1/2)
    (factor_bound hh (product_bound X.trial w) he))).congr' ?_
  filter_upwards [admissible_eventually X] with t ht
  simp only [bond,promoted_levels X ht,promoted_product X ht,g]

lemma promote_site (X : FiniteTrial) (k n : ℕ) (e : Fin n → Bool) (ha : Tiny a) :
    Tendsto (fun t => siteAt (promote X t).trial k n a e)
      (𝓝[>] 0) (𝓝 (siteAt X.trial k n a e)) := by
  have hh := small_fan ha (m:=1/2) (by constructor <;> norm_num)
  let g (u : ℕ → Fin n → Block k) :=
    log (valueAt a fun i => sign (e i)*product X.trial (fun j => u j i))
  have hg : Measurable g := by unfold g valueAt;fun_prop
  have hb (u) : g u ∈ Icc (log (lower n)) (log (upper n)) := by
    refine log_mem (lower_pos n) (site_bound hh ?_)
    intro i
    simpa only [abs_mul,abs_sign,one_mul] using product_bound X.trial (fun j => u j i)
  apply (shift_cascade X (Measure.pi (fun _ : Fin n => uniform k)) hg hb).congr'
  filter_upwards [admissible_eventually X] with t ht
  simp only [siteAt,promoted_levels X ht,promoted_product X ht,g,tailSeq]
  rfl

lemma promote_value (X : FiniteTrial) (p : ℕ) (b : ℝ) (ha : Tiny a) :
    Tendsto (fun t => J (promote X t).trial p b a) (𝓝[>] 0) (𝓝 (J X.trial p b a)) := by
  have hh := small_fan ha (m:=1/2) (by constructor <;> norm_num)
  unfold J
  refine Tendsto.sub ?_ (((promote_bond X p (e:=1) (by norm_num) ha).add
    (promote_bond X p (e:=-1) (by norm_num) ha)).div_const _ |>.const_mul _)
  apply tendsto_integral_filter_of_dominated_convergence (fun n : ℕ => (n:ℝ)*log 2)
  · exact Eventually.of_forall fun _ => .of_discrete
  · exact Eventually.of_forall fun t => Eventually.of_forall fun n =>
      (Real.norm_eq_abs _).trans_le (bounded_degree hh (promote X t).trial n _)
  · exact (poisson_first _).mul_const _
  · exact Eventually.of_forall fun n => tendsto_finsetSum _ fun e _ =>
      (promote_site X _ n e ha).const_mul _


/-- The extra root in the mesh presentation does not lower the infimum
relative to finite lists of strictly positive exponents and no root. -/
theorem unrestricted_positive (hp : 1 ≤ p) (b : ℝ) (ha : Tiny a) :
    unrestricted p b a = ⨅ X : PositiveTrial, J X.trial p b a := by
  let Q : FiniteTrial := ⟨[],by simp,fun _ => 0,measurable_const,fun _ => by simp⟩
  let _ : Nonempty FiniteTrial := ⟨Q⟩
  let _ : Nonempty PositiveTrial := ⟨promote Q 0⟩
  have hb := lower_bound hp b (small_fan ha (m:=1/2) (by constructor <;> norm_num))
  have hl : BddBelow (Set.range (fun X : PositiveTrial => J X.trial p b a)) :=
    hb.mono (by rintro _ ⟨x,rfl⟩;exact ⟨x.trial,rfl⟩)
  apply le_antisymm
  · exact le_ciInf (fun X => ciInf_le hb X.trial)
  · rw [unrestricted_finite]
    refine le_ciInf fun X => ge_of_tendsto (promote_value X p b ha) ?_
    exact Eventually.of_forall fun t => ciInf_le hl (promote X t)

end
end OddSpin.Literal
