module
public import Selection.Proposals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Finite-size error and the limit of the offset in the trial Hamiltonian. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology Sparse.Process
open scoped ENNReal
noncomputable section
namespace Sparse.Proposals
variable {X Q : Type} [Fintype Q] {v : X → Q → ℝ} {L : Rate Q} {b t c : ℝ} {n k : ℕ}
    {W : (Fin k → Q) → ℝ}

def reduced (t : ℝ) (n : ℕ) := t - t / n
def correction (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) (n : ℕ) :=
  let A := full n W (reduced t n) L
  n * mass A - (iid p n).E (fun i => A fun w => w i)

def fullCost (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) (n : ℕ) :=
  let A := full n W (reduced t n) L
  cost (iid p n) (A + failures n A)

theorem graph_intensity (u : ℝ) (n : ℕ) :
    (n:ℝ) * (n * reduced (u/2) n / (n:ℝ)^2) = u * n.choose 2 / (n:ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  have h : (n.choose 2:ℝ)*2 = n*(n-1:ℝ) := by
    have hi : n.choose 2 * 2 = n * (n - 1) := by
      simpa [Nat.choose_one_right] using (Nat.choose_succ_right_eq n 1)
    have hj := congrArg (Nat.cast : ℕ → ℝ) hi
    simpa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)] using hj
  field_simp
  unfold reduced
  field_simp
  nlinarith [congrArg (u * ·) h]

theorem reduced_range (ht : 0 ≤ t) (hn : 0 < n) :
    reduced t n ∈ Set.Icc 0 t :=
  ⟨sub_nonneg.mpr (div_le_self ht (by exact_mod_cast hn : (1:ℝ) ≤ n)),
    sub_le_self _ (by positivity)⟩

theorem finite_error (hl : Valid L b) (hw : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Selection.Dist Q) (hn : 2 ≤ (n:ℝ)) (hb : b < n) :
    |fullCost p W t L n / n - free p n W t L / n| ≤
      b^2 * (t + mass L) / ((n:ℝ)-1) + (b+1)^2 * t / n := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  have : NeZero n := ⟨hn0.ne'⟩
  let A := full n W (reduced t n) L
  have ha : Valid A b := full_valid hl hw (reduced_range ht hn0).1
  let D := graphRate (V:=Fin n) W (t/n)
  have hd : Valid D b := graph_valid hl.ge hw (by positivity)
  have he : full n W t L = A + D := by
    dsimp [A,D,full,reduced]
    rw [add_right_comm, ← graph_add,sub_add_cancel]
  have hc : ∀ z ∈ Set.Icc 0 b, phi z ≤ (b+1)^2 := by
    intro z hz
    exact (phi_le_square hz.1).trans (by nlinarith [hz.1,hz.2,hl.ge])
  rw [free,he,← sub_div,abs_div,abs_of_pos hn']
  apply (div_le_div_of_nonneg_right (abs_sub_le _ (cost (iid p n) A) _) hn'.le).trans
  rw [add_div]
  apply add_le_add
  · apply (div_le_div_of_nonneg_right (failure_cost ha hn hb (iid p n)) hn'.le).trans
    unfold A
    rw [full_mass]
    have h : 0 < (n:ℝ)-1 := by linarith
    field_simp
    gcongr
    exact (reduced_range ht hn0).2
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (ha.cost_mono hd _))]
    have h := ha.cost_add_le hd (iid p n) hc
    have hm : mass D = t := by rw [show D = _ from rfl,graph_mass,Fintype.card_fin,
      mul_div_cancel₀ _ hn'.ne']
    rw [hm] at h
    exact div_le_div_of_nonneg_right (by linarith) hn'.le

theorem corrected_cost (hl : Valid L b) (hw : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Selection.Dist Q) (hc : Tendsto (fun n => free p n W t L / n) atTop (𝓝 c)) :
    Tendsto (fun n => fullCost p W t L n / n) atTop (𝓝 c) := by
  have htend := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h : Tendsto (fun n : ℕ => fullCost p W t L n / n - free p n W t L / n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht' := (tendsto_const_nhds (x:=b^2*(t+mass L))).div_atTop
      (tendsto_atTop_add_const_right _ (-1) htend)
    have ht'' := (tendsto_const_nhds (x:=(b+1)^2*t)).div_atTop htend
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa only [add_zero,← sub_eq_add_neg] using ht'.add ht'')
    filter_upwards [htend.eventually (eventually_ge_atTop 2),
      htend.eventually (eventually_gt_atTop b)] with n hn hb
    exact finite_error hl hw ht p hn hb
  simpa only [sub_add_cancel,zero_add] using h.add hc


theorem number_limit (hl : Valid L b) (hw : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Selection.Dist Q) :
    Tendsto (fun n : ℕ => correction p W t L n / (n:ℝ)^2) atTop (𝓝 (t+mass L)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_const_nhds (x:= t + b * (t + mass L))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n:ℝ) := by positivity
  let A := full n W (reduced t n) L
  have ha : Valid A b := full_valid hl hw (reduced_range ht hn).1
  let D := (iid p n).E (fun i => A fun w => w i)
  have he : mass A = n * (reduced t n + mass L) := full_mass _ _ _
  have hx : D ∈ Set.Icc 0 (b * mass A) := (iid p n).bounds ha.probe
  have hy : D ≤ b * (n * (t + mass L)) := by
    refine hx.2.trans ?_
    rw [he]
    have := hl.nn
    gcongr
    exact (reduced_range ht hn).2
  rw [Real.norm_eq_abs]
  change |((n:ℝ)*mass A - D) / (n:ℝ)^2 - (t + mass L)| ≤ _
  rw [he,reduced,abs_le]
  constructor <;> field_simp <;>
    nlinarith only [hy,hx.1,mul_nonneg hn'.le ht,
      mul_nonneg hl.nn (mul_nonneg hn'.le (add_nonneg ht hl.mass_nn))]

theorem offset_limit (hl : Valid L b) (hw : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Selection.Dist Q) :
    Tendsto (fun n : ℕ => correction p W t L n * log (1-1/(n:ℝ)) / n)
      atTop (𝓝 (-(t+mass L))) := by
  have htend := (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := (number_limit hl hw ht p).mul htend
  rw [mul_neg_one] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [neg_div,←sub_eq_add_neg]
  field_simp

variable [MeasurableSpace X] {ξ : Measure X}
def hamiltonian (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (ξ : Measure X) (v : X → Q → ℝ) (n : ℕ) :=
  (∫ y, log (partition (iid p n) n (multipliers W v) y)
    ∂recorded (iid p n) (intensity ξ n k (reduced t n)) n (multipliers W v)) / n

/-- Limit of the expected log partition with all success and failure factors. -/
theorem hamiltonian_limit [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] (r : Realizes ξ v L)
    (hl : Valid L b) (hv : ∀ x, v x ∈ box Q 0 b)
    (hw : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) (p : Selection.Dist Q)
    (hc : Tendsto (fun n => free p n W t L / n) atTop (𝓝 c)) :
    Tendsto (hamiltonian p W t ξ v) atTop (𝓝 (c - (t + mass L))) := by
  rw [sub_eq_add_neg]
  apply ((corrected_cost hl hw ht p hc).add (offset_limit hl hw ht p)).congr'
  have hu := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hu.eventually (eventually_ge_atTop 2),hu.eventually (eventually_gt_atTop b),
    eventually_gt_atTop 0] with n hn hb hn0
  have : NeZero n := ⟨hn0.ne'⟩
  have ht' := (reduced_range ht hn0).1
  have hr := r.model n (show 0 ≤ W from fun z => (hw z).1) ht'
  have hm : ∀ x : Marks X n k, multipliers W v x ∈ box (Config Q n) 0 b := by
    rintro (e|⟨i,x⟩) z
    · exact hw _
    · exact hv x _
  rw [hamiltonian,finite_comparison hr (full_valid hl hw ht') hm hn hb,add_div]
  rfl

end Sparse.Proposals
