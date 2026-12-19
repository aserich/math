module

public import OddSpin.Distinct

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
Strict concavity of the Poisson star from distinct singleton moments.
-/

theorem secant_le {S : ℝ → ℝ} (h : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) S)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hxy : x < y) {z : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) :
    (y-z)*S x + (z-x)*S y ≤ (y-x)*S z := by
  have hp := sub_pos.mpr hxy
  have hsum : (y-z)/(y-x)+(z-x)/(y-x)=1 := by field_simp; ring
  have hz : (y-z)/(y-x)*x+(z-x)/(y-x)*y=z := by field_simp; ring
  have hh := h.2 hx hy (div_nonneg (sub_nonneg.mpr hzy) hp.le)
     (div_nonneg (sub_nonneg.mpr hxz) hp.le) hsum
  simp only [smul_eq_mul,hz] at hh
  field_simp at hh
  linarith

theorem strict_of_local {S : ℝ → ℝ} (h : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) S)
    {ε : ℝ} (he : 0 < ε)
    (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, s < t → t-s < ε →
      S s + S t < 2*S ((s+t)/2)) :
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) S := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy hne a b ha hb hab
  wlog hxy : x < y generalizing x y a b
  · have hh' := this hy hx hne.symm hb ha (by linarith) (lt_of_le_of_ne (le_of_not_gt hxy) hne.symm)
    rwa [add_comm, add_comm (b • y)] at hh'
  let z := a*x + b*y
  have hax : z-x = b*(y-x) := by unfold z; rw [show a=1-b by linarith]; ring
  have hby : y-z = a*(y-x) := by unfold z; rw [show b=1-a by linarith]; ring
  have hp := sub_pos.mpr hxy
  have hxz : 0 < z-x := hax.symm ▸ (mul_pos hb hp)
  have hyz : 0 < y-z := hby.symm ▸ (mul_pos ha hp)
  let r := min (ε/4) (min (z-x) (y-z))
  have hr : 0 < r := lt_min (by positivity) (lt_min hxz hyz)
  have hr₁ : r ≤ ε/4 := min_le_left _ _
  have hr₂ : r ≤ z-x := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : r ≤ y-z := (min_le_right _ _).trans (min_le_right _ _)
  have hs : z-r ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  have ht : z+r ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  have hmid := hh _ hs _ ht (by linarith) (by linarith)
  rw [show (z-r+(z+r))/2=z by ring] at hmid
  have hs' := secant_le h hx hy hxy (z := z-r) (by linarith) (by linarith)
  have ht' := secant_le h hx hy hxy (z := z+r) (by linarith) (by linarith)
  have hu : (y-z)*S x + (z-x)*S y < (y-x)*S z := by
    linarith [mul_lt_mul_of_pos_left hmid hp]
  rw [hax,hby] at hu
  change a*S x + b*S y < S z
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Counts → ℝ} {R : Counts → E} {C B : ℝ}

theorem Joining.strict (h : Joining F R C) (hb : ∀ n, |diff F n| ≤ B)
    (hd : R left ≠ R right) {d : ℝ≥0} (hd0 : 0 < (d:ℝ)) :
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site F d) := by
  let D := ‖R left - R right‖^2
  have hp : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd))
  have hb' : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  apply strict_of_local (h.concave d) (ε := D / ((d:ℝ)/2*(D+4*B))) (by positivity)
  intro s hs t ht hst hw
  apply h.local_strict hb hd hd0 hs ht hst
  rw [lt_div_iff₀ (by positivity)] at hw
  change (d:ℝ)/2 * (t-s) * (D+4*B) < D
  linarith

/-- All rates d>0. A single positive-weight moment separating the two
    singleton lists suffices for strictness. The change on replacing one
    field is uniformly bounded in the bounded-coupling model. -/
theorem Expansion.strict {ι : Type*} {M : Counts → ι → ℝ} {k : ι → ℕ} {w : ι → ℝ}
    (h : Expansion F M k w C) (hb : ∀ n, |diff F n| ≤ B)
    (hd : ∃ i, 0 < w i ∧ M left i ≠ M right i) {d : ℝ≥0} (hd0 : 0 < (d:ℝ)) :
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site F d) := by
  obtain ⟨R,hj,hR⟩ := build_gram h.growth h.weight h.even
  apply hj.strict hb _ hd0
  obtain ⟨i,hi,hm⟩ := hd
  intro heq
  have he : gram w M left i = gram w M right i := by
    rw [← hR,← hR,heq]
  exact hm (mul_left_cancel₀ (Real.sqrt_pos.mpr hi).ne' he)

end
end OddSpin.Join
