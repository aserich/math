module
public import Selection.TotalCorrelation
public import Selection.Pin

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k n : ℕ} {u : Fin k → Dist Q} {μ : Fin k → Trial Q}
  {W : (Fin k → Q) → ℝ} {a s t b : ℝ} {p : Dist Q} {ν : Trial Q}

theorem bary_product (h : ∀ i, Bary (u i) (μ i)) (z : Fin k → Q) :
    tensor (fun i => av (μ i)) (fun q => joint q z) = joint u z := by
  induction k with
  | zero => simp [tensor]
  | succ k ih =>
    let F := fun q : Fin k → Dist Q => joint q (Fin.tail z)
    let D := fun i : Fin k => av (μ i.succ)
    have hl := tensor_mean (D := D) fun _ => av_mean _
    have hf : Continuous F := (Dist.continuous_apply _).comp joint_ct
    have hh : tensor D F = joint (Fin.tail u) (Fin.tail z) :=
      ih (μ := Fin.tail μ) (u := Fin.tail u) (fun i => h i.succ) _
    rw [tensor]
    have he (x : Dist Q) (q : Fin k → Dist Q) :
        joint (Fin.cons x q) z = x (z 0) * F q := by
      simp only [joint_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,F,Fin.tail]
    simp only [he]
    change av (μ 0) (fun x => tensor D (fun q => x (z 0) * F q)) = _
    simp only [hl.left _ hf,hh,av_right]
    rw [h 0 (z 0),joint_apply,joint_apply,Fin.prod_univ_succ]
    rfl

theorem bary_truth (h : ∀ i, Bary (u i) (μ i)) (f : (Fin k → Q) → ℝ) :
    tensor (fun i => av (μ i)) (fun q => (joint q).E f) = (joint u).E f := by
  have hr := tensor_mean (D := fun i => av (μ i)) (fun i => av_mean _)
  have hc (z : Fin k → Q) : Continuous fun q => joint q z :=
    (Dist.continuous_apply _).comp joint_ct
  simp only [Dist.E,mul_comm _ (f _)]
  rw [hr.sum univ (f := fun z q => f z * joint q z) (fun z _ => continuous_const.mul (hc z))]
  exact sum_congr rfl fun z _ => by rw [hr.left _ (hc z),bary_product h]

def slotTruth (W : (Fin k → Q) → ℝ) (i : Fin k) (q : Fin k → Dist Q) :=
  (q i).E (fun x => phi (slice W q i x))

theorem slotTruth_ct (W : (Fin k → Q) → ℝ) (i : Fin k) : Continuous (slotTruth W i) :=
  Dist.continuous_E (continuous_apply i) fun x =>
    phi_ct.comp ((continuous_apply x).comp (slice_u W i))

theorem bary_slot (h : ∀ i, Bary (u i) (μ i)) (W : (Fin k → Q) → ℝ) (i : Fin k) :
    tensor (fun i => av (μ i)) (slotTruth W i) =
      (u i).E (fun x => tensor (fun i => av (μ i)) (fun q => phi (slice W q i x))) := by
  have hr := tensor_mean (D := fun i => av (μ i)) (fun i => av_mean _)
  rw [← tensor_resample (D := fun i => av (μ i)) (fun i => av_mean _) (slotTruth_ct W i) i,
    ← hr.average (u i) (w := fun x q => phi (slice W q i x))
      (fun x => phi_ct.comp ((continuous_apply x).comp (slice_u W i)))]
  apply congrArg (tensor _)
  funext q
  simp only [slotTruth,Function.update_self,slice,Function.update_idem,(h i).linear]

theorem dependence_ct (h : 0 ≤ W) : Continuous (dependence W) := by
  rw [show dependence W = fun q => (joint q).E (fun z => phi (W z)) +
    ((k:ℝ)-1) * phi (multi W q) - ∑ i, slotTruth W i q from funext (dependence_eq h)]
  have hc : Continuous fun q => (joint q).E (fun z => phi (W z)) :=
    Dist.continuous_E joint_ct fun _ => continuous_const
  exact (hc.add ((continuous_const (y := ((k:ℝ)-1))).mul (phi_ct.comp (multi_u W)))).sub
      (continuous_finsetSum univ fun i _ => slotTruth_ct W i)

/-- The averaged factor penalty written in the terms charged to the
    single-site and single-factor experiments. -/
theorem tensor_dependence (h : ∀ i, Bary (u i) (μ i)) (hw : 0 ≤ W) :
    let E := tensor fun i => av (μ i)
    E (dependence W) = (joint u).E (fun z => phi (W z)) +
      ((k:ℝ)-1) * E (fun q => phi (multi W q)) -
      ∑ i, (u i).E (fun x => E (fun q => phi (slice W q i x))) := by
  have hr := tensor_mean (D := fun i => av (μ i)) fun i => av_mean _
  let f := fun z => phi (W z)
  have hc : Continuous fun q => (joint q).E f := Dist.continuous_E joint_ct fun _ => continuous_const
  have hd : Continuous fun q => phi (multi W q) := phi_ct.comp (multi_u W)
  have hs : Continuous fun q => ∑ i, slotTruth W i q :=
    continuous_finsetSum _ fun i _ => slotTruth_ct W i
  rw [show dependence W = fun q => (joint q).E f +
    ((k:ℝ)-1) * phi (multi W q) - ∑ i, slotTruth W i q from funext (dependence_eq hw)]
  dsimp only
  rw [hr.sub (f := fun q => (joint q).E f + ((k:ℝ)-1)*phi (multi W q))
    (hc.add (continuous_const.mul hd)) hs,hr.add hc (g := fun q => ((k:ℝ)-1)*phi (multi W q))
      (continuous_const.mul hd),hr.left _ hd,hr.sum univ (f := slotTruth W) (fun i _ => slotTruth_ct W i)]
  simp only [bary_truth h,bary_slot h,f]

end
end Selection

