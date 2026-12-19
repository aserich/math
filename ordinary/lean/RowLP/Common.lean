module

public import RowLP.Mixing

@[expose] public section

/-! The homogeneous Gaussian model for any fixed set of views.
The minimum proper cut is attained by separating a single view. -/

namespace RowLP.Common
open MultiView.Gaussian MultiView.Many Matrix Finset Real Filter Topology
open ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

-- Elementary sum identities as in MultiView.ManyCuts.
private theorem subtype_sum {J : Type*} [Fintype J] (p : J → Prop) [DecidablePred p]
    (f : J → ℝ) :
    ∑ i : Subtype p, f i.val = ∑ j, if p j then f j else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

private theorem unordered_sum (f : V × V → ℝ) (hz : ∀ a : V, f (a,a) = 0) :
    ∑ z, f z = ∑ p : Edge V, (f p.val + f p.val.swap) := by
  let up (z : V × V) : ℝ := if z.1 < z.2 then f z else 0
  let down' (z : V × V) : ℝ := if z.1 < z.2 then f z.swap else 0
  have he (z : V × V) : f z = up z + down' z.swap := by
    rcases z with ⟨a,b⟩
    rcases lt_trichotomy a b with h|h|h
    · simp [up,down',h,h.not_gt]
    · simp [up,down',h,hz]
    · simp [up,down',h,h.not_gt]
  calc
    _ = ∑ z, (up z + down' z.swap) := sum_congr rfl fun z _ => he z
    _ = (∑ z, up z) + ∑ z, down' z := by
      rw [sum_add_distrib, show ∑ z : V × V, down' z.swap = ∑ z, down' z from
        Equiv.sum_comp (Equiv.prodComm V V) down']
    _ = _ := by
      rw [sum_add_distrib, subtype_sum (fun z : V × V => z.1 < z.2) f,
        subtype_sum (fun z : V × V => z.1 < z.2) (fun z => f z.swap)]


theorem complete_cut (A : ℝ) (B : Finset V) :
    boundary (fun _ => A) B = (B.card:ℝ) * Bᶜ.card * A := by
  let f (p : V × V) := if p.1 ∈ B ∧ p.2 ∉ B then A else 0
  calc
    _ = ∑ p, f p := by
      rw [unordered_sum f (by simp [f]), boundary]
      apply sum_congr rfl
      intro p _
      by_cases h1 : p.val.1 ∈ B <;> by_cases h2 : p.val.2 ∈ B <;>
        simp [f,h1,h2]
    _ = ∑ u ∈ B, ∑ _v ∈ Bᶜ, A := by
      rw [Fintype.sum_prod_type]
      simp [f, ite_and, ← Finset.mem_compl]
    _ = _ := by simp [mul_assoc]

theorem lower_cut {A : ℝ} (ha : 0 ≤ A) (B : Finset V) (hb : B.Nonempty)
    (hp : B ≠ univ) :
    ((Fintype.card V:ℝ)-1)*A ≤ boundary (fun _ => A) B := by
  rw [complete_cut]
  apply mul_le_mul_of_nonneg_right _ ha
  have h1 : (1:ℝ) ≤ B.card := by exact_mod_cast card_pos.mpr hb
  have h2 : (1:ℝ) ≤ Bᶜ.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff B).mp hp))
  have h3 : (B.card:ℝ) + Bᶜ.card = Fintype.card V := by exact_mod_cast card_add_card_compl B
  linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

def failure (a : V) (n d : ℕ) (ρ : ℝ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Source V (Fin n) (Fin d)))).real
    {x | ∃ σ : Orders V (Fin n), ¬Wins a σ
      (linear (blocks (Fin d) ρ) (display σ (mixing ρ *ᵥ x.ofLp)))}

theorem common (a : V) (d : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hn : ∀ᶠ n in atTop, 0 ≤ ρ n) (ht : Tendsto ρ atTop (𝓝 0))
    {b : ℝ} (hb : 4 < ((Fintype.card V:ℝ) - 1)*b)
    (hs : ∀ᶠ n : ℕ in atTop, b * log n ≤ (d n:ℝ)*(ρ n)^2) :
    Tendsto (fun n => failure a n (d n) (ρ n)) atTop (𝓝 0) := by
  let G (n : ℕ) : Matrix (Coord V (Fin n) (Fin (d n))) (Source V (Fin n) (Fin (d n))) ℝ :=
    mixing (ρ n)
  let R (n : ℕ) : Edge V → Matrix (Fin (d n)) (Fin (d n)) ℝ := blocks _ (ρ n)
  have hu := ht.eventually_le_const (by norm_num : (0:ℝ)<1)
  have hc : ∀ᶠ n in atTop, Cross (G n) (R n) := by
    filter_upwards [hn, hu] with n h1 h2
    exact cross h1 h2
  have hcard : (1:ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  have hw (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Close (G n) h := by
    have hk : (0:ℝ) < Fintype.card V := by linarith
    filter_upwards [hn, hu, ht.eventually_le_const (div_pos hh hk)] with n h1 h2 h3
    intro v
    exact (close h1 h2 v).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀' hk).mp h3) (self_nonneg _))
  have he (n : ℕ) (k : Edge V) : frob (R n k) = (d n:ℝ)*(ρ n)^2 := by
    simp only [R, energy_common, Fintype.card_fin]
  have h := RowLP.gaussian a G R hc hw (γ := ((Fintype.card V:ℝ)-1)*b-4)
    (by linarith) (by
      filter_upwards [hs] with n hs'
      intro B hB hp
      simp only [he, add_sub_cancel]
      refine le_trans ?_ (lower_cut (by positivity) B hB hp)
      convert mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hcard) using 1
      ring)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) h
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ, hbad⟩ hs'
  exact hbad (RowLP.perturbed σ hs' _ (fun e => by
    change |linear (R n) (display σ (G n *ᵥ x.ofLp)) e -
      linear (R n) (G n *ᵥ x.ofLp) (reindex σ e)| ≤ (1:ℝ)
    simp [display_eq]))

/-- Explicit nonvacuous instances at every fixed positive margin. -/
theorem fixed_ratio (a : V) (b : ℝ) (hb : 4 < ((Fintype.card V:ℝ)-1)*b) :
    Tendsto (fun n : ℕ => failure a n n (√(b * log n / n))) atTop (𝓝 0) := by
  refine common a (fun n => n) (fun n => √(b * log n / n))
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hb ?_
  · have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have ht := (hl.const_mul b).sqrt
    simpa only [mul_zero, sqrt_zero, ← mul_div_assoc] using ht
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have he : 1 < (n:ℝ) := by exact_mod_cast hn
    have hlog := log_pos he
    have hcard : (1:ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
    have hp : 0 < b := by
      by_contra! hb'
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcard) hb']
    have hnp : 0 < (n:ℝ) := by linarith
    rw [sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)

end
end RowLP.Common
