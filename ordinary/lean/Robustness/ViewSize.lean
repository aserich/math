module
public import Robustness.CutRatio

@[expose] public section
open MultiView.Many MultiView.Many.Padding MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open RowLP.Stability hiding extract pad
noncomputable section
namespace RowLP.Width
variable {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]

open MultiView.Gaussian
variable {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ} {h : ℝ}

theorem op_bound (ha : A.PosDef) (hs : Small A h) (hh : 0 < h) (x : J → ℝ) :
    ((A-1)*ᵥ x) ⬝ᵥ ((A-1)*ᵥ x) ≤ h^2 * (x ⬝ᵥ x) := by
  let M := A - 1
  let y := M *ᵥ x
  have he : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ y := by
    have hm : Mᵀ = M := by
      unfold M
      rw [transpose_sub,transpose_one,← conjTranspose_eq_transpose_of_trivial,ha.1.eq]
    rw [dotProduct_mulVec,← mulVec_transpose,hm]
  have h₁ := (abs_le.mp (hs (h • x + y))).2
  have h₂ := (abs_le.mp (hs (h • x - y))).1
  rw [mulVec_add,mulVec_smul] at h₁
  rw [mulVec_sub,mulVec_smul] at h₂
  change (h • x + y) ⬝ᵥ (h • y + M *ᵥ y) ≤ _ at h₁
  change _ ≤ (h • x - y) ⬝ᵥ (h • y - M *ᵥ y) at h₂
  simp only [add_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,he] at h₁ h₂
  change y ⬝ᵥ y ≤ _
  apply le_of_mul_le_mul_left _ hh
  linarith only [h₁,h₂]

theorem cut_columns (ha : A.PosDef) (hs : Small A h) (hh : 0 < h)
    (p : J → Prop) [DecidablePred p] :
    frob (A.toBlock (fun j => ¬p j) p) ≤ (Fintype.card (Subtype p):ℝ) * h^2 := by
  unfold frob
  rw [← nsmul_eq_mul,← Finset.card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have hu := op_bound ha hs hh (Pi.single i.val (1:ℝ))
  rw [Matrix.mulVec_single,MulOpposite.op_one,one_smul,single_dotProduct,Pi.single_eq_same,mul_one,mul_one] at hu
  refine le_trans ?_ hu
  rw [dotProduct,dotProduct,← Fintype.sum_subtype_add_sum_subtype p]
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_self_nonneg _)
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  have hn : j.val ≠ i.val := fun h => j.property (h.symm ▸ i.property)
  simp [Matrix.col,one_apply_ne hn]

omit [Nontrivial V] in
theorem view_size (o : J → V) (ha : A.PosDef) (hs : Small (Raw.compact o A) h)
    (hh : 0 < h) (hu : h < 1) (i : V) :
    2*(1-h)^2 * logCut A (fun j => o j ∈ ({i}:Finset V)) ≤
      (Fintype.card {j // o j = i}:ℝ) * h^2 := by
  have hp := Raw.pad_positive o ha
  have hq : (Raw.compact o A).PosDef :=
    (Raw.normalized_pos hp).submatrix (e:=embed o) (fun _ _ h => congrArg Prod.snd h)
  rw [← pad_cut,← Raw.normalized_cut hp,Raw.compact_identity o ha,pad_cut]
  simp only [mem_singleton]
  exact (cut_energy hq hs hu _).trans (cut_columns hq hs hh _)

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (o : ∀ n, D n → V) (C : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.compact (o n) (C n)) h)

include pop weak in
theorem view_growth {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B)) (i : V) :
    Tendsto (fun n => (Fintype.card {j // o n j = i}:ℝ)/log n) atTop atTop := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hn : ({i}:Finset V) ≠ univ := fun h =>
    hj (mem_singleton.mp (h.symm ▸ mem_univ j))
  refine tendsto_atTop.2 fun A => ?_
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, A*h^2 < 2*(1-h)^2*(2+ε) := by
    exact (show Continuous (fun x : ℝ => A*x^2 - 2*(1-x)^2*(2+ε)) by fun_prop
      ).continuousWithinAt.eventually (gt_mem_nhds (by norm_num;linarith))
        |>.mono fun h hh => sub_neg.mp hh
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hh',hh''⟩ := (h2.and (h1.and h0)).exists
  filter_upwards [pop,weak h hh,info,eventually_gt_atTop (1:ℕ)] with n hp hw hi ht
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast ht)
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_right _ (show 0 < h^2 by positivity)
  have hv := view_size (o n) hp hw hh hh' i
  have hb := mul_le_mul_of_nonneg_left (hi {i} (singleton_nonempty _) hn)
    (show 0 ≤ 2*(1-h)^2 by positivity)
  linarith only [hv,hb,mul_le_mul_of_nonneg_right hh''.le hl.le]
end RowLP.Width
