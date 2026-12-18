module
public import Selection.Series

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

open Finset.HasAntidiagonal

theorem sum_diagonal {w : ℕ × ℕ → ℝ} (h : Summable w) :
    (∑' n, ∑ ij ∈ antidiagonal n, w ij) = ∑' i, ∑' j, w (i,j) := by
  conv_lhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← h.tsum_prod,← sigmaAntidiagonalEquivProd.tsum_eq w]
  symm
  exact ((sigmaAntidiagonalEquivProd.summable_iff (f := w)).mpr h).tsum_sigma'
    (fun _ => (hasSum_fintype _).summable)

def doub (L K : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) (ij : ℕ × ℕ) :=
  series L (fun v => series K f v ij.2) u ij.1

variable [Fintype S] {C : ℝ}

theorem Valid.quad_series (r : Valid L b) (hf : Continuous f) (h : Quad f C) (n : ℕ) :
    Quad (fun v => series L f v n) (C * ((b^2 * mass L)^n / n.factorial)) := by
  intro U hU v hv
  exact (r.series_bound n hf h hU hv).trans_eq (by ring)

theorem Valid.doub_sm (r : Valid L b) (s : Valid K a) (hf : Growth f) (u : S → ℝ) :
    Summable (doub L K f u) := by
  obtain ⟨C,hC,h⟩ := hf.quad
  let U := max 1 (vol u)
  have m := r.mass_nn
  have m' := s.mass_nn
  have hs := ((exp_series (b^2 * mass L)).summable.mul_left (C * U^2)).mul_of_nonneg
    (exp_series (a^2 * mass K)).summable (fun n => by dsimp; positivity)
    (fun n => by dsimp; positivity)
  apply Summable.of_norm_bounded hs
  rintro ⟨i,j⟩
  rw [Real.norm_eq_abs]
  exact (r.series_bound i (s.series_ct j hf.ct) (s.quad_series hf.ct h j)
    (le_max_left _ _) (le_max_right 1 (vol u))).trans_eq (by unfold U; ring)

theorem Valid.steps_evolve (r : Valid L b) (s : Valid K a) (hf : Growth f)
    (u : S → ℝ) (i : ℕ) :
    series L (evolve K f) u i = ∑' j, doub L K f u (i,j) := by
  obtain ⟨C,hC,h⟩ := hf.quad
  let U := max 1 (vol u) * b^i
  have hb := one_le_pow₀ (n := i) r.ge
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hb
  have hw : Continuous fun v : Fin i → S → ℝ => u * word v :=
    continuous_const.mul (word_ct i)
  have he := Supports.tsum (Supports.batch_s r.supp r.toRegular i)
    (r.batch_reg i).toRules (w := fun j v => series K f (u * word v) j)
    (fun j => (s.series_ct _ hf.ct).comp hw) ((s.evolve_ct hf).comp hw)
    ((exp_series (a^2 * mass K)).summable.mul_left (C * U^2))
    (fun j _ hv => s.series_bound j hf.ct h hU ((vol_mul u (box_abs (word_box hv))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hb))))
  change (batch L i fun v => ∑' j, series K f (u * word v) j) / i.factorial = _
  rw [he, ← tsum_div_const]
  rfl

theorem Valid.evolve_add_rate (r : Valid L b) (s : Valid K a) (hf : Growth f)
    (u : S → ℝ) : evolve (L+K) f u = evolve L (evolve K f) u := by
  calc
    _ = ∑' n, ∑ ij ∈ antidiagonal n, doub L K f u ij :=
      tsum_congr fun n => steps_terms r.toRegular s.toRegular hf.ct u n
    _ = _ := (sum_diagonal (r.doub_sm s hf u)).trans
      (tsum_congr fun i => (r.steps_evolve s hf u i).symm)

theorem Valid.evolve_le (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (hu : 0 ≤ u) (h : ∀ v, 0 ≤ v → f v ≤ g v) :
    evolve L f u ≤ evolve L g u :=
  (r.series_sm hf u).tsum_le_tsum (fun n => div_le_div_of_nonneg_right
    (r.steps_le n hf.ct hg.ct hu h) (Nat.cast_nonneg _)) (r.series_sm hg u)

theorem Valid.evolve_eq (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (hu : 0 ≤ u) (h : ∀ v, 0 ≤ v → f v = g v) :
    evolve L f u = evolve L g u :=
  le_antisymm (r.evolve_le hf hg hu fun v hv => (h v hv).le)
    (r.evolve_le hg hf hu fun v hv => (h v hv).ge)

theorem Valid.evolve_add (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (u : S → ℝ) :
    evolve L (fun v => f v + g v) u = evolve L f u + evolve L g u := by
  rw [evolve,evolve,evolve,← (r.series_sm hf u).tsum_add (r.series_sm hg u)]
  exact tsum_congr fun n => by rw [series,series,series,r.steps_add _ hf.ct hg.ct,add_div]

omit [Fintype S] in
theorem Regular.evolve_left (r : Regular L) (hf : Continuous f) (x : ℝ) (u : S → ℝ) :
    evolve L (fun v => x * f v) u = x * evolve L f u := by
  rw [evolve,evolve,← tsum_mul_left]
  exact tsum_congr fun n => by rw [series,series,r.steps_left _ hf, mul_div_assoc]

omit [Fintype S] in
theorem evolve_translated (L : Rate S) (f : (S → ℝ) → ℝ) (u v : S → ℝ) :
    evolve L f (u * v) = evolve L (fun w => f (w * v)) u := by
  unfold evolve series steps
  exact tsum_congr fun n => congrArg (· / (n.factorial : ℝ)) (congrArg (batch L n)
    (funext fun _ => congrArg f (mul_right_comm _ _ _)))

omit [Fintype S] in
theorem Regular.evolve_probe (r : Regular L) (u : S → ℝ) (i : S) :
    evolve L (fun v => v i) u = u i * exp (L (fun v => v i)) := by
  rw [evolve,← (exp_series (L (fun v => v i))).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun _ => by rw [series,r.steps_probe,mul_div_assoc]

end
end Selection

