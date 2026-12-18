module
public import OnePool.Affine

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density


namespace Repeated
variable {k d m : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
  (L : Fin d → Rate Bool) [NeZero k] [NeZero d]

/-- The expected increment in bits per copy of the full degree lists. -/
def paperL (t : ℝ) (u : Belief) :=
  ((d:ℝ)*(scheme v w).trialEnergy L t u +
    ∑ r, (1 - (atCheck w r).card * t) * checkCost (atCheck w r).card u) / log 2

theorem J_units (u : Belief) :
    paperJ v w L u = (d * (scheme v w).J L u + emptyCharge w) / log 2 := by
  rw [Scheme.J,mul_sub,penalty_eq,paperJ]
  ring

theorem L_units (t : ℝ) (u : Belief) :
    paperL v w L t u = (d * (scheme v w).insertion L t u + emptyCharge w) / log 2 := by
  rw [paperL,Scheme.insertion,mul_add,charge_sum,add_assoc,emptyCharge,← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun r _ => ?_
  rw [show (scheme v w).j r = (atCheck w r).card-1 from rfl]
  cases (atCheck w r).card with
  | zero => simp [checkCost_zero]
  | succ j =>
    simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.succ_ne_zero,↓reduceIte]
    field_simp
    ring

/-- Proposition 6, for every law, including asymmetric laws. -/
theorem insertion_bits (hL : ∀ i, Chan (L i) 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (u : Belief) :
    paperL v w L t u ≤ paperJ v w L u + k*(1-t) := by
  have hd := (Nat.cast_pos (α:=ℝ)).mpr (NeZero.pos d)
  have hc : (d:ℝ)*(scheme v w).mean = k := by
    rw [scheme_mean,mul_div_cancel₀ _ hd.ne']
  have hb := mul_le_mul_of_nonneg_left ((scheme v w).pointwise L hL ht u) hd.le
  rw [mul_add,← mul_assoc,hc] at hb
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [J_units,L_units,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
  linarith

theorem direction_bits (hL : ∀ i, Chan (L i) 2) (u y : Belief)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let x := chord fair u y s
    HasDerivWithinAt (fun t => paperJ v w L (chord fair u y t))
      ((∑ r, (atCheck w r).card * ∑' i, gradient ((atCheck w r).card-1) u y x
         ((scheme v w).B L x) i) / log 2) (Set.Icc (0:ℝ) 1) s := by
  have hd := (((((scheme v w).directional_derivative L hL u y hs).const_mul
    (d:ℝ))).add_const (emptyCharge w)).div_const (log 2)
  dsimp only at hd ⊢
  simp_rw [J_units]
  rw [charge_sum] at hd
  exact hd

theorem expansion_bits (hL : ∀ i, Chan (L i) 2) {j : ℕ} (hj : (scheme v w).Smallest j) :
    let u := pureLaw fair
    let y := (scheme v w).B L u
    Tendsto (fun s : ℝ => (paperJ v w L (chord fair u y s) - paperJ v w L u) / s^j)
      (𝓝[>] 0) (𝓝 ((∑ r, if (atCheck w r).card = j+1
        then (atCheck w r).card * checkCost (j+1) y else 0) / log 2)) := by
  let y := (scheme v w).B L (pureLaw fair)
  have he : (d:ℝ)*(scheme v w).leading j y = ∑ r, if (atCheck w r).card = j+1
        then (atCheck w r).card * checkCost (j+1) y else 0 := by
    rw [Scheme.leading,charge_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [show (scheme v w).j r = (atCheck w r).card-1 from rfl]
    cases (atCheck w r).card with
    | zero => simp
    | succ r =>
      by_cases h : r = j
      · simp [h]
      · simp [h]
  have h := (((scheme v w).zero_bias_expansion L hL hj).const_mul (d:ℝ)).div_const (log 2)
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [J_units,J_units]
  ring


/-- The intermediate, trial-dependent bound before replacing the
individual gains by one bit per edge. -/
theorem insertion_refined (hL : ∀ i, Chan (L i) 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (u : Belief) :
    paperL v w L t u ≤ paperJ v w L u +
      (1-t) * ∑ r, (atCheck w r).card * (checkCost (atCheck w r).card u / log 2) := by
  have he (r) : (1 - (atCheck w r).card * t) * checkCost (atCheck w r).card u =
      -((((atCheck w r).card:ℝ)-1) * checkCost (atCheck w r).card u) +
      (1-t) * ((atCheck w r).card * checkCost (atCheck w r).card u) := by ring
  have hd := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((scheme v w).thinner L hL ht u) (Nat.cast_nonneg d))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  simp_rw [paperL,paperJ,penalty,he,sum_add_distrib,sum_neg_distrib,
    ← mul_sum,← mul_div_assoc,← sum_div]
  simp only [div_eq_mul_inv] at hd ⊢
  linarith

theorem maximal_direction (hL : ∀ i, Chan (L i) 2)
    (hs : ∀ x, SymmetricLaw ((scheme v w).B L x))
    (hj : ∃ r, 2 ≤ (atCheck w r).card)
    {x : Belief} (hx : SymmetricLaw x)
    (hm : ∀ y, SymmetricLaw y → paperJ v w L y ≤ paperJ v w L x) :
    (typed v w L).step 1 (common k x) = common k x := by
  obtain ⟨r,hr⟩ := hj
  have hρ : 0 < (scheme v w).ρ r := by
    change 0 < ((Selection.Dist.uniform (Fin k)).image w) r
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (atCheck w r).card by omega)
    have hh := (Selection.Dist.uniform (Fin k)).image_E w
      (fun r' => if r' = r then 1 else 0)
    have hl : ((Selection.Dist.uniform (Fin k)).image w) r =
        (Selection.Dist.uniform (Fin k)).E (fun i => if w i = r then 1 else 0) := by
      refine Eq.trans ?_ hh
      simp [Selection.Dist.E]
    rw [hl,Selection.Dist.uniform_E]
    apply div_pos _ (Nat.cast_pos.mpr Fintype.card_pos)
    refine sum_pos' (fun i _ => ?_) ⟨u,mem_univ _,?_⟩
    · split <;> norm_num
    · simp [(mem_filter.mp hu).2]
  apply (fixed_iff v w L x).mpr
  refine (scheme v w).symmetric_maximizer L hL ⟨r,hρ,Nat.sub_pos_of_lt hr⟩ hx (hs x) ?_
  intro y hy
  have hl := hm y hy
  rw [J_units,J_units,div_le_div_iff_of_pos_right (Real.log_pos (by norm_num)),
    add_le_add_iff_right] at hl
  exact le_of_mul_le_mul_left hl (Nat.cast_pos.mpr (NeZero.pos _))
end Repeated
end Codes.Density
