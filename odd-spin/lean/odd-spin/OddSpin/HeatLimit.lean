module

public import OddSpin.StepTangent

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Extension of the Gaussian site to general distribution functions -/

structure CDF (B : ℝ → ℝ) : Prop extends Profile B where
  mono : Monotone B

variable {B C D : ℝ → ℝ} {c : ℝ}

lemma CDF.finite (h : CDF B) (hf : (Set.range B).Finite) : Stair B := by
  let g := fun y => sInf {t | y ≤ B t}
  refine ⟨h.toProfile,_,hf.image g,fun a b hab hs => ?_⟩
  have he (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : B y ≤ B x := by
    by_contra! hxy
    have hb : x ∈ lowerBounds {r | B y ≤ B r} :=
      fun z hz => le_of_not_gt fun h' => hxy.not_ge ((show B y ≤ B z from hz).trans (h.mono h'.le))
    have hg : g (B y) ∈ Ioo a b :=
      ⟨hx.1.trans_le (le_csInf ⟨y,by simp⟩ hb),lt_of_le_of_lt
        (csInf_le ⟨x,hb⟩ (show y ∈ {r | B y ≤ B r} by simp)) hy.2⟩
    exact disjoint_left.mp hs hg (mem_image_of_mem _ (mem_range_self _))
  obtain ⟨x,hx⟩ := exists_between hab
  exact ⟨⟨_,h.range x⟩,fun y hy => le_antisymm (he x y hx hy) (he y x hy hx)⟩

lemma CDF.reference (m : Coeff) (v : ℝ) : CDF (Heat.reference m v) := by
  refine ⟨(stair_ref _ _).toProfile,fun a b hab => ?_⟩
  unfold Heat.reference
  split <;> split
  · exact le_rfl
  · exact m.property.2
  · exfalso; linarith
  exact le_rfl

def quant (n : ℕ) (B : ℝ → ℝ) (t : ℝ) :=
  (⌊B t * (↑n+1)⌋₊ : ℝ) / (↑n+1)

lemma CDF.quant_le (h : CDF B) (n : ℕ) (t : ℝ) :
    quant n B t ≤ B t :=
  (div_le_iff₀ (by positivity : (0:ℝ) < ↑n+1)).mpr
    (Nat.floor_le (mul_nonneg (h.range t).1 (by positivity)))

lemma CDF.quant_bound (h : CDF B) (n : ℕ) (t : ℝ) :
    |quant n B t-B t| ≤ 1/(↑n+1) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (h.quant_le n t)),neg_sub,quant,
    sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  linarith [Nat.lt_floor_add_one (B t*((n:ℝ)+1))]

lemma CDF.quant_cdf (h : CDF B) (n : ℕ) : CDF (quant n B) := by
  have hm : Monotone (quant n B) := fun _ _ hab =>
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right (h.mono hab) (by positivity))))
      (by positivity)
  exact ⟨⟨hm.measurable,fun t => ⟨by unfold quant; positivity,
    (h.quant_le n t).trans (h.range t).2⟩⟩,hm⟩

lemma CDF.stairs (h : CDF B) (n : ℕ) : Stair (quant n B) := by
  apply (h.quant_cdf n).finite
  refine ((finite_Iic (n+1)).image (fun k : ℕ => (k:ℝ)/(↑n+1))).subset ?_
  rintro _ ⟨t,rfl⟩
  refine ⟨⌊B t*((n:ℝ)+1)⌋₊,Nat.floor_le_of_le ?_,rfl⟩
  push_cast
  exact mul_le_of_le_one_left (by positivity) (h.range t).2

def rate (n : ℕ) (c : ℝ) := c*(1/((n:ℝ)+1))

lemma rate_limit (c : ℝ) : Tendsto (fun n => rate n c) atTop (𝓝 0) := by
  simpa only [rate,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul c

lemma rate_mono (hc : 0 ≤ c) : Antitone fun n => rate n c :=
  fun _ _ h => mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)) hc

lemma CDF.dist_quant (h : CDF B) (hc : 0 ≤ c) (n : ℕ) :
    dist₁ 0 c (quant n B) B ≤ rate n c := by
  have hi := (h.quant_cdf n).gap h.toProfile 0 c
  simpa only [rate,dist₁,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using
    intervalIntegral.integral_mono_on hc hi (intervalIntegrable_const (c:=(1:ℝ)/(↑n+1)))
      (fun z _ => h.quant_bound _ z)

lemma CDF.approx (h : CDF B) (hc : 0 ≤ c) :
    Tendsto (fun n => dist₁ 0 c (quant n B) B) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rate_limit _)
    (fun _ => dist₁_nonneg _ _ hc) (h.dist_quant hc)

def site (c : ℝ) (B : ℝ → ℝ) := limUnder atTop (fun n => stepSite c (quant n B))

lemma CDF.tendsto_site (h : CDF B) (hc : 0 ≤ c) :
    Tendsto (fun n => stepSite c (quant n B)) atTop (𝓝 (site c B)) := by
  suffices CauchySeq (fun n => stepSite c (quant n B)) from
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete this)
  apply cauchySeq_of_le_tendsto_0 (fun n => rate n c) _ (rate_limit c)
  intro n m N h₁ h₂
  rw [dist_eq]
  refine (step_lip (h.stairs n) (h.stairs m) hc).trans ?_
  have ht := (h.quant_cdf n).triangle h.toProfile (h.quant_cdf m).toProfile hc
  rw [dist₁_comm 0 c B (quant m B)] at ht
  linarith [(h.dist_quant hc m).trans (rate_mono hc h₂),
    (h.dist_quant hc n).trans (rate_mono hc h₁)]

end
end OddSpin.Heat
