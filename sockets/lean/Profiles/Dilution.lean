module
public import Profiles.Transfer
public import Profiles.Floors

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
variable {Z : Type} {L : Filter Z} {size : Z → ℝ} {M t : ℝ}

def pieces (M : ℝ) (size : Z → ℝ) (w : ℕ × Z) := ⌊size w.2 / (scale w.1 + M)⌋₊

theorem pieces_large (hM : 0 < M) (h : Tendsto size L atTop) (n : ℕ) :
    Tendsto (fun z => pieces M size (n,z)) L atTop :=
  tendsto_nat_floor_atTop.comp (h.atTop_div_const (add_pos (scale_pos n) hM))

theorem pieces_limit (hM : 0 < M) (h : Tendsto size L atTop) (hs : ∀ z, 0 < size z) (n : ℕ) :
    Tendsto (fun z => (pieces M size (n,z):ℝ) / size z) L (𝓝 (1 / (scale n + M))) := by
  have hD := add_pos (scale_pos n) hM
  have ht := (tendsto_const_nhds (x := 1 / (scale n + M))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro z
    apply sub_le_iff_le_add.mpr
    rw [← add_div,le_div_iff₀ (hs _),one_div,inv_mul_eq_div]
    exact (Nat.lt_floor_add_one _).le
  · intro z
    rw [div_le_iff₀ (hs _),one_div,inv_mul_eq_div]
    exact Nat.floor_le (div_nonneg (hs z).le hD.le)

theorem pieces_ratio (hM : 0 < M) (h : Tendsto size L atTop) (hs : ∀ z, 0 < size z) :
    Tendsto (fun w : ℕ × Z => (pieces M size w:ℝ) / size w.2 * scale w.1)
      (atTop.curry L) (𝓝 1) := by
  refine two_limits (z := fun n z => (pieces M size (n,z):ℝ) / size z * scale n)
    (fun n => (pieces_limit hM h hs n).mul_const (scale n)) ?_
  have h₀ : Tendsto (fun n => M * (1 / scale n) + 1) atTop (𝓝 1) := by
    simpa [scale] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M).add_const 1
  simpa only [inv_one] using (h₀.inv₀ one_ne_zero).congr'
    (f₂ := fun n => 1 / (scale n + M) * scale n)
    (.of_forall fun n => by
      have := scale_pos n
      field_simp
      ring)

end
end Profiles

