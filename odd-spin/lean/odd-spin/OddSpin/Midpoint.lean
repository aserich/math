module

public import OddSpin.Counts

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
A quantitative dyadic proof of concavity from a midpoint bound.
No continuity or differentiability of any finite star value is needed.
-/

theorem gap_ge {g : ℝ → ℝ} {M : ℝ}
    (hmid : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      g s + g t ≤ 2 * g ((s+t)/2))
    (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, M ≤ g u) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ g u := by
  have q (n : ℕ) : ∀ u ∈ Set.Icc (0:ℝ) 1, M * (1/2)^n ≤ g u := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro u hu
      rw [pow_succ]
      rcases le_total u (1/2) with h | h
      · have hv : 2*u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
        have hh := hmid 0 (by simp) _ hv
        rw [h0, show (0+2*u)/2=u by ring] at hh
        linarith [ih _ hv]
      · have hv : 2*u-1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
        have hh := hmid 1 (by simp) _ hv
        rw [h1, show (1+(2*u-1))/2=u by ring] at hh
        linarith [ih _ hv]
  intro u hu
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul M
  rw [mul_zero] at ht
  exact le_of_tendsto ht (Eventually.of_forall fun n => q n u hu)

theorem chord_mem {x y u : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (1-u)*x + u*y ∈ Set.Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hx hy (sub_nonneg.mpr hu.2) hu.1 (by ring)

theorem concave_of_midpoint {S : ℝ → ℝ} {B : ℝ}
    (hmid : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      S s + S t ≤ 2 * S ((s+t)/2))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, |S u| ≤ B) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) S := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb' hab
  let g := fun u : ℝ => S ((1-u)*x + u*y) - ((1-u)*S x + u*S y)
  have hc : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ g u := by
    apply gap_ge (M := -2*B)
    · intro s hs t ht
      have hh := hmid _ (chord_mem hx hy hs) _ (chord_mem hx hy ht)
      rw [show ((1-s)*x+s*y+((1-t)*x+t*y))/2 =
            (1-(s+t)/2)*x+(s+t)/2*y by ring] at hh
      unfold g
      linarith
    · simp [g]
    · simp [g]
    · intro u hu
      have h := (abs_le.mp (hb _ (chord_mem hx hy hu))).1
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hb _ hx)).2 (sub_nonneg.mpr hu.2)
      have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hb _ hy)).2 hu.1
      unfold g
      linarith
  have h := hc b ⟨hb',by linarith⟩
  unfold g at h
  rw [show 1-b=a by linarith] at h
  exact sub_nonneg.mp h

end
end OddSpin.Join
