module
public import Selection.TrialDerivative

/-! Directional derivatives of the unconstrained Bethe functional. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection
variable {Q : Type} [Fintype Q] {k : ℕ} {μ ν ρ : Trial Q} {p : Dist Q}
  {W : Config Q k → ℝ} {s t b : ℝ} {L K : Rate Q}

theorem Valid.cost_sandwich (r : Valid L b) (k : Valid K b) (p : Dist Q)
    {c d : ℝ} (h : ∀ x ∈ Set.Icc (0:ℝ) 1,
      av (update p (blend L K x)) (gain K) - av (update p (blend L K x)) (gain L)
      ∈ Set.Icc c d) : cost p K - cost p L ∈ Set.Icc c d := by
  refine ⟨r.cost_compare k p (fun x hx => (h x hx).1),?_⟩
  have hc : -d ≤ cost p L - cost p K := by
    refine k.cost_compare r p ?_
    intro x hx
    have hu := (h (1-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩).2
    rw [show blend L K (1-x) = blend K L x by
      rw [blend,blend,sub_sub_cancel,add_comm]] at hu
    linarith
  linarith

theorem cost_divided {R : ℝ → Rate Q} (h : ∀ s, Valid (R s) b) (p : Dist Q)
    {D : ℝ × Set.Icc (0:ℝ) 1 → ℝ} (hc : Continuous D)
    (hd : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ x : Set.Icc (0:ℝ) 1,
      let m := update p (blend (R 0) (R s) x.val)
      av m (gain (R s)) - av m (gain (R 0)) = s * D (s,x))
    {d : ℝ} (h0 : ∀ x, D (0,x) = d) : RightRate (fun s => cost p (R s)) 0 d := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := nearby (D:={z | ε/2 ≤ |D z - d|})
    (isClosed_le continuous_const (hc.sub continuous_const).abs) (z:=0)
    (fun x => show ¬ ε/2 ≤ |D (0,x)-d| by rw [h0, sub_self,abs_zero]; linarith)
  filter_upwards [near01, hu.filter_mono nhdsWithin_le_nhds] with s hs hh
  have hi : cost p (R s) - cost p (R 0) ∈ Set.Icc (s*(d-ε/2)) (s*(d+ε/2)) := by
    apply (h 0).cost_sandwich (h s)
    intro x hx
    rw [hd s hs ⟨x,hx⟩]
    obtain ⟨ha,hb⟩ := abs_lt.mp (lt_of_not_ge (show ¬ε/2 ≤ |D (s,⟨x,hx⟩)-d| from hh _))
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hs.1.le,
      mul_le_mul_of_nonneg_left (by linarith) hs.1.le⟩
  rw [zero_add,Real.dist_eq]
  have hl := (le_div_iff₀ hs.1).mpr ((mul_comm _ _).trans_le hi.1)
  have hr := (div_le_iff₀ hs.1).mpr (hi.2.trans_eq (mul_comm _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem bethe_site_rate (l : Valid L b) (hw : ∀ i, W i ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Dist Q) (μ ν : Trial Q) : RightRate
    (fun s => cost p (L + messages t W (chord p μ ν s))) 0
    (t * slotSlope W μ ν (response p W t L μ)) := by
  let R := fun s => L + messages t W (chord p μ ν s)
  have hR : ∀ s, Valid (R s) b := fun _ => l.plus (messages_valid l.ge hw ht _)
  have vr : Varies R := by
    intro A _ a f ha hf
    exact (l.vary hf).add
      (messages_var (s:=fun _ : ℝ => t) (U:=fun _ => W)
        continuous_const continuous_const (chord_ct p μ ν) ha hf)
  let m := fun z : ℝ × Set.Icc (0:ℝ) 1 => update p (blend (R 0) (R z.1) z.2.val)
  have hv : Varies (fun z : ℝ × Set.Icc (0:ℝ) 1 => blend (R 0) (R z.1) z.2.val) := by
    intro A _ a f ha hf
    have hx := (continuous_subtype_val.comp continuous_snd).comp ha
    exact ((continuous_const.sub hx).mul ((hR 0).vary hf)).add
      (hx.mul (vr ha.fst hf))
  have hm : Continuous m := Varies.update_ct @hv
    (fun z => (hR 0).mix (hR z.1) z.2.property) continuous_const
  obtain ⟨D,hD,he,h0⟩ := cross_secant p W μ ν continuous_fst hm
  refine cost_divided hR p (D := fun z => t * D z) (continuous_const.mul hD) ?_ ?_
  · intro s hs x
    have heq := he (s,x)
    dsimp only at heq
    rw [clip01_eq ⟨hs.1.le,hs.2⟩] at heq
    change av (m (s,x)) (gain (L + messages t W (chord p μ ν s))) -
      av (m (s,x)) (gain (L + messages t W (chord p μ ν 0))) = _
    rw [av_gain_add l.toRegular,av_gain_add l.toRegular,chord_zero p μ ν clip01_zero]
    linarith only [congrArg (fun z => t*z) heq]
  · intro x
    rw [h0 _ clip01_zero]
    have hblend : blend (R 0) (R 0) x.val = R 0 := by
      rw [blend,← add_smul,sub_add_cancel,one_smul]
    simp only [m,hblend]
    simp only [R,chord_zero p μ ν clip01_zero,response]

theorem bethe_direction (l : Valid L b) (hw : ∀ i, W i ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Dist Q) (μ ν : Trial Q) : RightRate (fun s => value p W t L (chord p μ ν s)) 0
    (t * (slotSlope W μ ν (response p W t L μ) - slotSlope W μ ν μ)) := by
  obtain ⟨E,hE,he,h0⟩ := energy_secant p W μ ν
  have hen : RightRate (fun s => energy W (chord p μ ν s)) 0 (energySlope W μ ν) := by
    rw [← h0]
    refine hE.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [near01] with s hs
    rw [zero_add,chord_zero p μ ν clip01_zero,he, clip01_eq ⟨hs.1.le,hs.2⟩,
      mul_div_cancel_left₀ _ hs.1.ne']
  have hv := bethe_site_rate l hw ht p μ ν
  unfold RightRate at hv hen
  rw [slotSlope_base p,show t * (slotSlope W μ ν (response p W t L μ) -
    ((k:ℝ)-1)*energySlope W μ ν) = t * slotSlope W μ ν (response p W t L μ) -
      ((k:ℝ)-1)*t*energySlope W μ ν by ring]
  refine (hv.sub (hen.const_mul (((k:ℝ)-1)*t))).congr' ?_
  exact Eventually.of_forall fun s => by unfold value; ring

theorem maximal_direction (l : Valid L b) (hw : ∀ i, W i ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (hm : Bary p μ) (hn : Bary p ν)
    (hmax : ∀ ξ, Bary p ξ → value p W t L ξ ≤ value p W t L μ) :
    t * (slotSlope W μ ν (response p W t L μ) - slotSlope W μ ν μ) ≤ 0 := by
  apply le_of_tendsto (bethe_direction l hw ht p μ ν)
  filter_upwards [near01] with s hs
  rw [chord_zero p μ ν clip01_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax _ (chord_bary hm hn _))) hs.1.le

theorem strict_second_fixed (l : Valid L b) (hw : ∀ i, W i ∈ Set.Icc 0 b) (ht : 0 < t)
    (hm : Bary p μ) (hmax : ∀ ξ, Bary p ξ → value p W t L ξ ≤ value p W t L μ)
    (hd : ∀ ξ, Bary p ξ → ξ ≠ μ → 0 < secondVariation W μ ξ) :
    response p W t L μ = μ := by
  have hβ : Bary p (response p W t L μ) :=
    (l.plus (messages_valid l.ge hw ht.le μ)).update_bary p
  by_contra hn
  exact not_lt.mpr (maximal_direction l hw ht.le hm hβ hmax) (mul_pos ht (hd _ hβ hn))

