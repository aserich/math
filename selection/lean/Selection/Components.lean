import Selection.SeedOrder
import Selection.ErasureValue

/-! The hard Potts entropy. An arbitrarily weak independent channel selects
the largest solution even when the unperturbed equation has several roots. -/
open Selection Selection.Optimizers Real Finset Filter Topology
noncomputable section
namespace Sparse.Potts
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {d s r : ℝ}
local notation "p₀" => Dist.uniform Q
local notation "q₀" => (Fintype.card Q : ℝ)
local notation "W₀" => table Q 2 1

theorem seed_bounds (hs : 0 < s) (hd : 0 ≤ d) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (he : step s d r = r) {μ : Trial Q} (hf : Fixed p₀ W₀ (d/2) μ) :
    bethe p₀ W₀ (d/2) μ ≤ (s+d*r-r-d/2*r^2)*log q₀ := by
  have ht : 0 ≤ d/2 := by positivity
  have hu := (fixed_iff table_box (cap Q) ht).mp hf
  have l := seed_valid (Q:=Q) hs.le
  have m := messages_valid (cap Q) table_box ht μ
  have hb := m.below_add l p₀
  rw [response,zero_add] at hu
  rw [hu,add_comm] at hb
  obtain ⟨ν,hν,hv⟩ := comparable_fixed (p:=p₀) l table_box ht (μ:=μ) (Or.inl hb)
  rw [seed_unique hs hd hr he hν,erase_value hs.le hd hr he] at hv
  refine le_trans ?_ hv
  rw [← value_zero,value,value,zero_add,add_comm]
  linarith only [m.cost_mono l p₀]

theorem selected_root (hd : 0 ≤ d) {μ : Trial Q} (hf : Fixed p₀ W₀ (d/2) μ) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, step 0 d r = r ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, step 0 d x = x → x ≤ r) ∧
      bethe p₀ W₀ (d/2) μ ≤ (0+d*r-r-d/2*r^2)*log q₀ := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x hx he using fun n => scalar_root (hu n).le hd
  obtain ⟨r,hr,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hx
  have hs := ht.comp hφ.tendsto_atTop
  refine ⟨r,hr,?_,?_,?_⟩
  · have hc : Continuous (fun z : ℝ × ℝ => step z.1 d z.2) := by unfold step; fun_prop
    have hh := (hc.tendsto (0,r)).comp (hs.prodMk_nhds hl)
    exact tendsto_nhds_unique (hh.congr (fun n => he (φ n))) hl
  · intro y hy hy'
    apply ge_of_tendsto hl
    exact Eventually.of_forall fun n => scalar_order (hu (φ n)) (hx _).1 (he _).le
      (show y ≤ step (u (φ n)) d y from hy'.ge.trans
        (sub_le_sub_left (exp_le_exp.mpr (by linarith [hu (φ n)])) _))
  · have hc : Continuous (fun z : ℝ × ℝ => (z.1+d*z.2-z.2-d/2*z.2^2)*log q₀) := by fun_prop
    exact ge_of_tendsto ((hc.tendsto (0,r)).comp (hs.prodMk_nhds hl))
      (Eventually.of_forall fun n => seed_bounds (hu (φ n)) hd (hx _) (he _) hf)

theorem component_entropy (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (d : ℝ) (hd : 0 ≤ d) :
    let W := fun z : Fin 2 → Q => if z 0 = z 1 then (Fintype.card Q : ℝ) else 0
    ∃ r ∈ Set.Icc (0:ℝ) 1, r = 1 - exp (-(d*r)) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - exp (-(d*x)) → x ≤ r) ∧
      Tendsto (Statement.conditional (Dist.uniform Q) W (d/2)) atTop
        (𝓝 (log (Fintype.card Q) * (1-r) * (1-d/2*(1-r)))) := by
  intro W
  have hw : W = table Q 2 1 := (funext equality_table).symm
  rw [hw]
  have h : 0 ≤ table Q 2 1 := fun i => (table_box i).1
  have ht : 0 ≤ d/2 := by positivity
  obtain ⟨μ,hf,hmax,hlim⟩ := entropy_limit (Dist.uniform Q) h ht
  obtain ⟨r,hr,he,hg,hu⟩ := selected_root hd hf
  have hz : seed Q 0 = 0 := zero_smul _ _
  have hx := erase_update (Q:=Q) le_rfl hd hr (s:=0)
  rw [hz,he] at hx
  have hy := (fixed_iff table_box (cap Q) ht).mpr hx
  have hl := hmax _ hy
  rw [fixed_entropy h ht hf,fixed_entropy h ht hy] at hl
  have hv := erase_value (Q:=Q) le_rfl hd hr he
  rw [hz,value_zero] at hv
  have hb := le_antisymm hu (hv.symm.trans_le (le_of_add_le_add_left hl))
  refine ⟨r,hr,by simpa only [step,zero_add] using he.symm,?_,?_⟩
  · intro x hx' he'
    exact hg x hx' (by simpa only [step,zero_add] using he'.symm)
  rw [fixed_entropy h ht hf,prior_entropy,hard_truth,hb] at hlim
  have heq : log (Fintype.card Q) - d/2*log (Fintype.card Q) +
      (0+d*r-r-d/2*r^2)*log (Fintype.card Q) =
      log (Fintype.card Q)*(1-r)*(1-d/2*(1-r)) := by ring
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (Statement.conditional_eq _ h ht n).symm

end Sparse.Potts
