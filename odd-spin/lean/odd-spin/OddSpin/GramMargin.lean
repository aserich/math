module

public import OddSpin.TiltedNormal
public import OddSpin.ProbBounds

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.OneStep
noncomputable section

/-! Uniform lower eigenvalue bound and stability in the five moments. -/

lemma energy_zero {v : Vec} (h : energy v = 0) : v = 0 := by
  funext i
  exact sq_eq_zero_iff.mp (le_antisymm ((coor_le v i).trans_eq h) (sq_nonneg _))

lemma energy_scale (t : ℝ) (v : Vec) : energy (t • v) = t^2 * energy v := by
  simp [energy, mul_pow, Finset.mul_sum]

lemma form_scale (t : ℝ) (v : Vec) (A : Mat) : form A (t • v) = t^2 * form A v := by
  rw [form_sum,form_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring

lemma compact_energy : IsCompact {v : Vec | energy v = 1} := by
  have hc : Continuous energy := by unfold energy; fun_prop
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := fun _ : Fin 3 => (-1:ℝ))
    (b := fun _ => (1:ℝ))) (isClosed_eq hc continuous_const)
  intro v hv
  change energy v = 1 at hv
  constructor <;> intro i <;> nlinarith [coor_le v i]

lemma exists_strong {A : Mat} (hA : ∀ v, v ≠ 0 → 0 < form A v) :
    ∃ κ > (0:ℝ), strong (2*κ) A := by
  have hne : {v : Vec | energy v = 1}.Nonempty :=
    ⟨![1,0,0],by simp [energy,Fin.sum_univ_succ]⟩
  have hc : Continuous (form A) := by
    unfold form
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  obtain ⟨v,hv,hmin⟩ := compact_energy.exists_isMinOn hne hc.continuousOn
  change energy v = 1 at hv
  have ho := hA v (by rintro rfl; simp [energy] at hv)
  refine ⟨form A v / 2, by positivity, ?_⟩
  intro w
  rcases (energy_nonneg w).eq_or_lt with h|h
  · rw [energy_zero h.symm]; simp [form,energy]
  let t := (Real.sqrt (energy w))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t^2 * energy w = 1 := by
    unfold t
    rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  have hl : form A v ≤ form A (t • w) := hmin (show energy (t • w) = 1 by rw [energy_scale,he])
  rw [form_scale] at hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith [congrArg (fun z => form A v * z) he]

def dGram (A B : Mat) := ∑ i, ∑ j, (A i j-B i j)^2

lemma dGram_nonneg (A B : Mat) : 0 ≤ dGram A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma form_change (A B : Mat) (v : Vec) :
    (form A v - form B v)^2 ≤ (energy v)^2 * dGram A B := by
  have eq : form A v - form B v =
      ∑ i : Fin 3 × Fin 3, v i.1 * v i.2 * (A i.1 i.2-B i.1 i.2) := by
    rw [form_sum, form_sum,Fintype.sum_prod_type]
    simp only [mul_sub, Finset.sum_sub_distrib]
  have he : ∑ i : Fin 3 × Fin 3, (v i.1*v i.2)^2 = (energy v)^2 := by
    rw [Fintype.sum_prod_type, energy, sq]
    simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [eq,← he]
  have hd : dGram A B = ∑ i : Fin 3 × Fin 3, (A i.1 i.2-B i.1 i.2)^2 :=
    (Fintype.sum_prod_type (fun i : Fin 3 × Fin 3 => (A i.1 i.2-B i.1 i.2)^2)).symm
  rw [hd]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem stable_strong {A B : Mat} {κ : ℝ} (hκ : 0 < κ)
    (hA : strong (2*κ) A) (h : dGram A B ≤ κ^2) : strong κ B := by
  intro v
  have hh : (form A v - form B v)^2 ≤ (energy v*κ)^2 := by
    rw [mul_pow]
    exact (form_change A B v).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have ht := le_of_sq_le_sq hh (mul_nonneg (energy_nonneg _) hκ.le)
  linarith [hA v]

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

def error (X : Base Ω S) (l : ℕ → ℝ) (j : ℕ) :=
  ∫ w, (mom X j w - l j)^2 ∂X.outer

lemma error_int (X : Base Ω S) (l : ℝ) (j : ℕ) :
    Integrable (fun w => (mom X j w - l)^2) X.outer := by
  refine int_bdd (by fun_prop) (C := (1 + |l|)^2) fun w => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [mom_bound X j w])) _

def fromMom (l : ℕ → ℝ) : Mat := fun i j => l (i.val+j.val+1)
def meanError (X : Base Ω S) (l : ℕ → ℝ) :=
  ∫ w, dGram (fromMom l) (gram X w) ∂X.outer

lemma gram_int (X : Base Ω S) (l : ℕ → ℝ) :
    Integrable (fun w => dGram (fromMom l) (gram X w)) X.outer := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  simp_rw [sub_sq_comm (fromMom l i j)]
  exact error_int X _ _

lemma gram_error (X : Base Ω S) (l : ℕ → ℝ) :
    meanError X l = ∑ i : Fin 3, ∑ j : Fin 3, error X l (i.val+j.val+1) := by
  have hi (i j : Fin 3) : Integrable (fun w => (fromMom l i j - gram X w i j)^2) X.outer := by
    simp_rw [sub_sq_comm (fromMom l i j)]
    exact error_int X _ _
  unfold meanError dGram
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [sub_sq_comm (fromMom l i j)]
  rfl

theorem few_bad (X : Base Ω S) {l : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hs : strong (2*κ) (fromMom l)) :
    (1-X.outer.real (good X κ)) * κ^2 ≤ meanError X l := by
  rw [← probReal_compl_eq_one_sub (good_meas X κ)]
  apply Twist.good_integral (gram_int X l) (fun _ => dGram_nonneg _ _)
    (good_meas X κ).compl (le_refl _) (sq_nonneg _)
  intro i hi
  exact le_of_not_gt fun h => hi (stable_strong hκ hs h.le)

theorem most_good {X : ℝ → Base Ω S} {l : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hs : strong (2*κ) (fromMom l))
    (he : ∀ j ∈ Set.Icc 1 5, Tendsto (fun a => error (X a) l j) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun a => (X a).outer.real (good (X a) κ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have herr : Tendsto (fun a => meanError (X a) l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp_rw [gram_error]
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun j _ =>
        he (i.val+j.val+1) (by constructor <;> omega)))
    simpa using hsum
  have hh := tendsto_const_nhds (x := (1:ℝ)) |>.sub (herr.div_const (κ^2))
  rw [zero_div,sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
  · intro a
    change 1 - meanError (X a) l / κ^2 ≤ _
    rw [sub_le_comm,le_div_iff₀ (sq_pos_of_pos hκ)]
    exact few_bad (X a) hκ hs
  · intro a
    exact measureReal_le_one

end
end OddSpin.OneStep
