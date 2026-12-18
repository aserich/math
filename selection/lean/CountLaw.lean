import CountSeries
open Selection Real Finset MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Sparse.Counts
variable {S J : Type} [Fintype S] [Fintype J] {a b : ℝ}

/-- The conditional observation experiment, with coordinates indexed by ordered tuples. -/
def law (a : ℝ) (V : J → S → ℝ) (x : S) :=
  Measure.pi (fun i => poissonMeasure (a * V i x).toNNReal)

omit [Fintype S] in
theorem coordinates (a : ℝ) (V : J → S → ℝ) (x : S) :
    iIndepFun (fun i (y : J → ℕ) => y i) (law a V x) ∧
    ∀ i, MeasurePreserving (fun y : J → ℕ => y i) (law a V x)
      (poissonMeasure (a * V i x).toNNReal) := by
  exact ⟨iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable),
    fun i => measurePreserving_eval _ i⟩

/-- Weight of each label at a particular observed count vector. -/
def massAt (p : Selection.Dist S) (a : ℝ) (V : J → S → ℝ) (y : J → ℕ) (x : S) :=
  p x * (law a V x).real {y}

theorem count_entropy (p : Selection.Dist S) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (V : J → S → ℝ) (hv : ∀ i, V i ∈ box S 0 b) :
    HasSum (fun y : J → ℕ =>
      total (massAt p a V y) * entropy (posterior p (massAt p a V y)))
      (av (update p (∑ i, a • point (V i))) entropy) := by
  classical
  have hr : Valid (∑ i, a • point (V i)) b :=
    valid_sum _ hb fun i _ => (Valid.point hb (hv i)).scale ha
  rw [hr.update_test _ entropy_ct]
  let e := (Fintype.equivFin J).symm
  let e' := e.arrowCongr (Equiv.refl ℕ)
  apply e'.hasSum_iff.mp
  rw [← e.sum_comp (fun i => a • point (V i))]
  refine (family p ha hb (V ∘ e) (fun i => hv (e i)) p.nn).congr_fun ?_
  intro y
  change total (massAt p a V (e' y)) * entropy (posterior p (massAt p a V (e' y))) = _
  rw [← weighted_eq p entropy (show 0 ≤ massAt p a V (e' y) from
    fun i => mul_nonneg (p.nn i) measureReal_nonneg)]
  congr 1
  funext x
  rw [massAt,Measure.real_def,law,Measure.pi_singleton,ENNReal.toReal_prod]
  congr 1
  symm
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [e',pm,Measure.real_def]

variable {Q : Type} [Fintype Q] {k : ℕ}

def joint (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  massAt (iid p n) ((n:ℝ)*t/n^k) (fun i : Fin k → Fin n => fun z => W (z ∘ i))

def conditionalEntropy (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  ∑' y, total (joint p W t n y) * entropy (posterior (iid p n) (joint p W t n y))

def mutualInformation (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  entropy (iid p n) - conditionalEntropy p W t n

theorem series_bridge (p : Selection.Dist Q) {W : Config Q k → ℝ} (hw : 0 ≤ W)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    conditionalEntropy p W t n / n = Statement.conditional p W t n ∧
    mutualInformation p W t n / n = entropy p - Statement.conditional p W t n := by
  obtain ⟨b,hb,hv⟩ := finite_cap W hw
  have h := count_entropy (iid p n) (by positivity : 0 ≤ (n:ℝ)*t/n^k) hb
    (fun i : Fin k → Fin n => fun z => W (z ∘ i)) (fun _ i => hv _)
  have he : (∑ i : Fin k → Fin n, ((n:ℝ)*t/n^k) • point (fun z : Config Q n => W (z ∘ i))) =
      graphRate W t := by
    funext f
    simp [graphRate,point,mul_sum]
  have hid : conditionalEntropy p W t n / n = Statement.conditional p W t n := by
    rw [Statement.conditional_eq p hw ht,graphEntropy,← he,← h.tsum_eq]
    rfl
  have hi : entropy (iid p n) = n * entropy p := by
    simpa using! entropy_joint (fun _ : Fin n => p)
  exact ⟨hid,by rw [mutualInformation,sub_div,hid,hi,mul_div_cancel_left₀ _ (cast_pos n).ne']⟩

theorem information_limit (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ)
    (hw : 0 ≤ W) (ht : 0 ≤ t) :
    ∃ μ, Statement.fixed p W t μ ∧
      (∀ ν, Statement.fixed p W t ν → Statement.uncertainty W t ν ≤ Statement.uncertainty W t μ) ∧
      Tendsto (fun n : ℕ => mutualInformation p W t n / n) atTop
        (𝓝 (entropy p - Statement.uncertainty W t μ)) := by
  obtain ⟨μ,hf,hm,hl⟩ := Statement.conditional_selection p W t hw ht
  refine ⟨μ,hf,hm,(tendsto_const_nhds.sub hl).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (series_bridge p hw ht n).2.symm
end Sparse.Counts
