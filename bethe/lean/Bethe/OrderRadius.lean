module
public import Bethe.Visible

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-- Uniform in graph size. In addition to the scan error we can prescribe
a common component-radius cutoff for comparing policies. -/
theorem order_radius {c L δ : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ k s : ℕ, 0 < k ∧ log (1+c)/(k:ℝ) ≤ δ ∧
      ∀ {G : Graph} (M : Model G) {Q : Palette}, M.c = c → M.unroll.Exact Q →
      G.Clean k → G.bounded d → (∀ e, 0 < M.w e) → (∀ e, |log (M.w e)| ≤ L) →
      ∃ U : ScanLaw G.E Bool, (M.frame Q.toPaint).Causal s U.θ ∧
        M.pressure ≤ (U.value M.bondEnergy - M.normSum) / G.n + 2*δ := by
  let D := L+2*log (1+c)
  let A := d*(1+D^2)
  have hl := log_pos (show 1 < 1+c by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (log (1+c)/δ)
  obtain ⟨m,hm⟩ := exists_nat_gt ((A/δ)^2)
  have hk' : 0 < (k:ℝ) := (div_pos hl hδ).trans hk
  have hm' : 0 < (m:ℝ) := (sq_nonneg _).trans_lt hm
  have hK := (div_lt_iff₀ hδ).mp hk
  rw [mul_comm] at hK
  have hM : A < δ*√(m:ℝ) := by
    rw [mul_comm,← div_lt_iff₀ hδ]
    exact lt_of_not_ge (fun h => hm.not_ge ((Real.sq_sqrt hm'.le).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) h 2)))
  refine ⟨k,(k+1)*(m-1),by exact_mod_cast hk',(div_le_iff₀ hk').mpr hK.le,?_⟩
  intro G M Q he ht hg hd hw hl'
  subst c
  obtain ⟨U,hu,h⟩ := ScanLaw.finite_comparison (H:=M.bondEnergy)
    (M.scored_local ht hδ.le hg hK.le hL hl') (M.scored_attractive hδ.le)
    (fun y => (M.scored_gap hδ.le (active y)).1)
    (fun y => (M.scored_gap hδ.le (active y)).2) ((k+1)*(m-1)) m
    (by exact_mod_cast hm') le_rfl
  refine ⟨U,hu,?_⟩
  rw [M.bondEnergy_partition hw,Fintype.card_bool,Nat.cast_ofNat] at h
  have h1 : 2*G.m*(1+D^2)/√(m:ℝ) ≤ G.n*δ := by
    rw [div_le_iff₀ (sqrt_pos.mpr hm')]
    have hn := G.n_pos
    calc
      _ ≤ ((d:ℝ)*G.n)*(1+D^2) := mul_le_mul_of_nonneg_right (G.edges_bound hd) (by positivity)
      _ = G.n * A := by unfold A;ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hM.le hn.le).trans_eq (by ring)
  change (log (G.Z M.c M.b M.w)-M.normSum)/G.n ≤ _
  rw [div_le_iff₀ G.n_pos,add_mul,div_mul_cancel₀ _ G.n_pos.ne']
  change log _ ≤ U.value M.bondEnergy + 2*G.m*(1+D^2)/√(m:ℝ) + G.n*δ at h
  linarith only [h,h1]

end
end Bethe
