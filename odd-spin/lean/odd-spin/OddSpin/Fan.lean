module
public import OddSpin.Rectangles

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Every symmetric single-cut law is in the compact completion -/
open Set Moment OneStep
variable {n : ℕ} {m : ℝ} {T : Shape} {x : Box forest}

abbrev Plan := Law (Law Val)

def pairSign := coin 1 1 one_pos one_pos false true
def arms (q : Law Val) := pairSign.bind₂ q (fun b r => polarized (sign b*r.val))
def fan (m : ℝ) (P : Plan) : Mark [m] :=
  node 0 (P.map (fun q => node m (arms q)))

lemma spin_bd (b : Bool) (v : Val) : |sign b * v.val| ≤ 1 := by
  rw [abs_mul,abs_sign,one_mul]; exact abs_le.mpr v.prop

lemma arms_pol (q : Law Val) (k : ℕ) :
    (arms q).avg (fun w => pol w ^ k) = signedMoment (toPM q) k := by
  unfold arms
  rw [Law.bind₂_avg,pairSign,coin_avg]
  simp_rw [polarized_pol (spin_bd _ _)]
  rw [signedMoment,scalar,toPM_int]
  rcases Nat.even_or_odd k with h|h
  · simp only [sign,one_mul,neg_one_mul,h.neg_pow,ite_eq_left h]; ring
  · simp only [sign,one_mul,neg_one_mul,h.neg_pow,ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    simp [Law.avg]

lemma fan_read (m : ℝ) (P : Plan) (hn : 0<n) (ht : Good n T) :
    moment (fan m P) sign n T =
      ∫ y, treeProduct m (signedMoment y) n T ∂(direct P).toMeasure := by
  rw [moment_zero _ hn ht.1,direct,toPM_int,Law.map_avg]
  simp only [fan,kids_node,Law.map_avg]
  apply Law.congr
  intro i
  rw [moment,test,treeProduct]
  apply Finset.prod_congr rfl
  intro S hs
  rw [kids_node,←arms_pol]
  apply Law.congr
  intro j
  exact thermal_test _ ht ((range_small _).sub (part_sub hs))

lemma fan_sym (hm : m≤1) (P : Plan) : Same (vec (fan m P)) (symmetric m (direct P)) := by
  apply same_of_at (vec_cube _) (sym_cube _ _)
  intro i
  rw [raw_dist (vec_cube _) (sym_cube _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [good_ae _,read_sym hm (direct P) i] with T ht h
  simp only [vec,coord_raw _ _ _ ht.1,fan_read _ _ (by unfold degree;omega) ht,h,
    sub_self,abs_zero,Pi.zero_apply]

def fanRecord (hm : m ∈ Ioo (0:ℝ) 1) (P : Plan) : Record :=
  ⟨[m],⟨hm.1,hm.2.le,trivial⟩,fan m P⟩

lemma fan_limit {P : ℕ → Plan} {z : Directing} (ht : Tendsto (fun n => direct (P n)) atTop (𝓝 z))
    (hm : m ∈ Ioo (0:ℝ) 1) : Approaches (fun n => (fanRecord hm (P n)).box) (symmetric m z) := by
  intro i
  exact (sym_cont ht m i).congr' (Eventually.of_forall fun n =>
    (dist_congr (fan_sym hm.2.le (P n)) (symmetric m z) i).symm)

theorem sym_mem (hm : m ∈ Ioo (0:ℝ) 1) (z : Directing) : symmetric m z ∈ domain := by
  obtain ⟨P,hP⟩ := approximate_direct z
  exact ⟨sym_cube _ _,Heat.plateau_profile m (block_range z),_,fan_limit hP hm⟩



lemma projected_mem (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ domain) :
    proj (forestCut m) m x ∈ domain := by
  obtain ⟨z,hz⟩ := project_mark hx hm
  refine domain_equiv (sym_mem hm z) (proj_cube _ _ hx.1) ?_ (fun i => (hz i).symm)
  let r := (pairCut m).avg (pair x) (pairCell m)
  have he : pair (proj (forestCut m) m x) = Replica.plateau m r := by
    funext t
    change (if decide (m < t) = true then (pairCut m).avg (pair x)
      (decide (m < t)) else 0) = _
    by_cases h : m < t
    · simp [h,Replica.plateau,r,pairCell]
    · simp [h,Replica.plateau]
  rw [he]
  refine Heat.plateau_profile m ⟨?_,(abs_le.mp ((pairCut m).avg_bound zero_le_one
    hx.1.pair_bd (pairCell m))).2⟩
  exact div_nonneg (integral_nonneg (fun t => (hx.2.1.range t).1)) measureReal_nonneg

lemma sym_level (m : ℝ) (z : Directing) : OneLevel (forestCut m) m (symmetric m z) := by
  classical
  intro i
  cases i with
  | zero =>
    change (pairCut m).Coarse (Replica.plateau m _)
    refine ⟨fun b : Bool => if b then block (Tree.generate z) 1 1 else 0,
      fun i hi => ite_eq_right (by change i = false at hi; simp [hi]),?_⟩
    exact Eventually.of_forall fun t => by simp [pairCut,Replica.plateau]
  | succ i =>
    change (cut (degree (i+1)) m).Coarse _
    refine ⟨fun b => if evenBlocks b then Tree.mixed b z else 0,fun j hj => ?_,EventuallyEq.rfl⟩
    exact ite_eq_right (of_decide_eq_false hj)

lemma same_level {y : Box forest} (h : Same x y) (hy : OneLevel (forestCut m) m y) :
    OneLevel (forestCut m) m x := by
  intro i
  obtain ⟨g,hg,h'⟩ := hy i
  exact ⟨g,hg,(h i).trans h'⟩

lemma level_mean {ι : Type} [MeasurableSpace ι] [Countable ι] (μ : Measure ι)
    {u : ι → Box forest} (hu : ∀ i, OneLevel (forestCut m) m (u i)) :
    OneLevel (forestCut m) m (expected μ u) := by
  intro j
  choose g h hv using fun n => hu n j
  refine ⟨fun b => ∫ n, g n b ∂μ,fun i hi => ?_,?_⟩
  · simp [fun n => h n i hi]
  filter_upwards [ae_all_iff.mpr hv] with w hw
  exact integral_congr_ae (Eventually.of_forall hw)


lemma level_limit {u : ℕ → Box forest} (hu : ∀ i, Cube (u i)) (hx : Cube x)
    (ht : Approaches u x) (h : ∀ i, OneLevel (forestCut m) m (u i)) :
    OneLevel (forestCut m) m x := by
  intro i
  have hc : TendstoInMeasure (axis forest i).law (fun n => u n i) atTop (x i) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have he := ENNReal.tendsto_ofReal (ht i)
    rw [ENNReal.ofReal_zero] at he
    apply he.congr
    intro n
    have hg := ((hu n).int i).sub (hx.int i)
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hg]
    rfl
  choose g h hv using fun n => h n i
  obtain ⟨φ,_,hφ⟩ := hc.exists_seq_tendsto_ae
  refine ⟨fun b => limsup (fun n => g (φ n) b) atTop,fun b hb => ?_,?_⟩
  · simp [fun n => h n b hb]
  filter_upwards [hφ,ae_all_iff.mpr hv] with w hw hw'
  exact (show Tendsto (fun n => g (φ n) ((part (forestCut m) m i).code w)) atTop (𝓝 (x i w)) from
    hw.congr (fun n => hw' _)).limsup_eq.symm

end
end OddSpin.Layer
