import Selection.Erasure

/-! A positive rate of exact color reports rules out all fixed laws except
the scalar erasure solution. The argument includes nonsymmetric trials. -/
open Selection Selection.Optimizers Real Finset Filter Topology
noncomputable section
namespace Sparse.Potts
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {d s r : ℝ}
local notation "p₀" => Dist.uniform Q
local notation "q₀" => (Fintype.card Q : ℝ)
local notation "W₀" => table Q 2 1

theorem step_mem (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    step s d r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),
    sub_le_self _ (exp_pos _).le⟩

theorem scalar_root (hs : 0 ≤ s) (hd : 0 ≤ d) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, step s d r = r := by
  have hc : Continuous (fun x => step s d x - x) := by unfold step; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (step s d 1 - 1) (step s d 0 - 0) from
      ⟨sub_nonpos.mpr (step_mem hs hd zero_le_one).2,
       sub_nonneg.mpr (step_mem hs hd le_rfl).1⟩)
  exact ⟨r,hr,sub_eq_zero.mp he⟩

theorem scalar_order (hs : 0 < s) {x y : ℝ} (hx : 0 ≤ x)
    (hu : step s d x ≤ x) (hl : y ≤ step s d y) : y ≤ x := by
  by_contra! h
  have hp := hx.trans_lt h
  let a := x/y
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one hp).mpr h
  have he : a*y = x := div_mul_cancel₀ _ hp.ne'
  have hc := convexOn_exp.2 (Set.mem_univ (-(s+d*y))) (Set.mem_univ (-s))
    ha (sub_nonneg.mpr ha'.le) (by ring)
  simp only [smul_eq_mul] at hc
  rw [show a * -(s+d*y) + (1-a) * -s = -(s+d*x) by rw [← he]; ring] at hc
  have ht := mul_pos (sub_pos.mpr ha') (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)))
  unfold step at hu hl
  linarith [mul_le_mul_of_nonneg_left hl ha]

omit [DecidableEq Q] in
theorem erase_mono {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hle : x ≤ y) : Below (erase Q x) (erase Q y) := by
  intro f hf
  rw [erase_eval hx hf.ct,erase_eval hy hf.ct]
  have h := bary_jensen (color_mean p₀) hf
  rw [mixture_eq _ _ _ hf.ct] at h
  linarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h)]

omit [DecidableEq Q] in
theorem erase_top {μ : Trial Q} (hm : Bary p₀ μ) : Below μ (erase Q 1) := by
  intro f hf
  rw [erase_eval (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) hf.ct,
    sub_self,zero_mul,zero_add,one_mul,← hm.linear]
  apply av_mono _ hf.ct (E_p_ct _)
  intro x
  have h := bary_jensen (color_mean x) hf
  rwa [mixture_eq _ _ _ hf.ct] at h

theorem seed_unique (hs : 0 < s) (hd : 0 ≤ d) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (he : step s d r = r) {μ : Trial Q}
    (hm : response p₀ W₀ (d/2) (seed Q s) μ = μ) : μ = erase Q r := by
  have l := seed_valid (Q:=Q) hs.le
  have ht : 0 ≤ d/2 := by positivity
  have hb := response_bary l table_box ht p₀ μ
  rw [hm] at hb
  have hc : Continuous (erase Q) := chord_ct _ _ _
  have h0 : Below (erase Q 0) μ := by
    rw [erase,chord_zero _ _ _ (clip01_eq (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩))]
    exact hb.bottom
  have h1 := erase_top hb
  have hA := (show IsCompact (Set.Icc (0:ℝ) 1) from isCompact_Icc).inter_right (below_closed hc (continuous_const (y:=μ)))
  have hB := (show IsCompact (Set.Icc (0:ℝ) 1) from isCompact_Icc).inter_right (below_closed (continuous_const (y:=μ)) hc)
  obtain ⟨x,⟨hx,hx'⟩,hmx⟩ := hA.exists_isMaxOn
    ⟨0,⟨le_rfl,zero_le_one⟩,h0⟩ continuous_id.continuousOn
  obtain ⟨y,⟨hy,hy'⟩,hmy⟩ := hB.exists_isMinOn
    ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩ continuous_id.continuousOn
  have hu := Below.response_le l table_box ht p₀ (show Below (erase Q x) μ from hx')
  have hl := Below.response_le l table_box ht p₀ (show Below μ (erase Q y) from hy')
  rw [hm,erase_update hs.le hd hx] at hu
  rw [hm,erase_update hs.le hd hy] at hl
  have hx1 : step s d x ≤ x := hmx ⟨step_mem hs.le hd hx.1,hu⟩
  have hy1 : y ≤ step s d y := hmy ⟨step_mem hs.le hd hy.1,hl⟩
  exact Below.antisymm (Below.trans hy' (erase_mono hy hr (scalar_order hs hr.1 he.le hy1)))
    (Below.trans (erase_mono hr hx (scalar_order hs hx.1 hx1 he.ge)) hx')

end Sparse.Potts
