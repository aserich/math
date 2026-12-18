module
public import OnePool.ZeroBias

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

local notation "o₀" => pureLaw fair

theorem chord_symm {u v : Belief} (hu : SymmetricLaw u) (hv : SymmetricLaw v)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : SymmetricLaw (chord fair u v s) := by
  intro f hf
  rw [chord_eval fair u v hs (hf.comp (permute_ct _)),chord_eval fair u v hs hf,hu f hf,hv f hf]

theorem right_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Set.Icc (0:ℝ) 1) 0)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ f 0) : a ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[Set.Icc 0 1 \ {0}] 0 from
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs using ⟨⟨hs.1.le,hs.2⟩,hs.1.ne'⟩)))
  apply le_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h s ⟨hs.1.le,hs.2⟩)) hs.1.le

theorem direction_nn (j : ℕ) (u v : Belief) (i : ℕ) :
    0 ≤ gradient j u v u v i := by
  rw [gradient,mul_assoc _ (_ - _) (_ - _),← sq]
  have hc := (coeff_pos i)
  have he := (moment_range u i).1
  positivity

theorem direction_pos {j : ℕ} (hj : 0 < j) {u v : Belief} (hu : u ≠ o₀)
    {i : ℕ} (hi : moment u i ≠ moment v i) : 0 < ∑' i, gradient j u v u v i := by
  refine (diagonal_series j u v u v).summable.tsum_pos (direction_nn _ _ _) i ?_
  rw [gradient,mul_assoc _ (_ - _) (_ - _),← sq]
  have hc := coeff_pos i
  have he := moment_pos hu i
  have hx := sub_ne_zero.mpr hi.symm
  positivity

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)


theorem informative (hL : ∀ a, Chan (L a) 2)
    (hj : ∃ r, 0 < P.ρ r ∧ 0 < P.j r)
    {u : Belief} (hu : SymmetricLaw u) (hv : SymmetricLaw (P.B L u))
    (h : ∀ w, SymmetricLaw w → P.J L w ≤ P.J L u) (hne : u ≠ o₀) :
    P.B L u = u := by
  have hd := P.directional_derivative L hL u (P.B L u) (s:=0) (by simp)
  have he := right_nonpos hd (by
    intro t ht
    simpa only [chord_left] using (h _ (chord_symm hu hv ht)))
  simp only [chord_left] at he
  symm
  apply moment_ext hu hv
  intro i
  by_contra hi
  obtain ⟨r,hr,hjr⟩ := hj
  apply he.not_gt
  refine mul_pos P.mean_pos (sum_pos' (fun s _ =>
    mul_nonneg (P.ρ.nn s) (tsum_nonneg (direction_nn _ _ _))) ⟨r,mem_univ _,?_⟩)
  exact mul_pos hr (direction_pos hjr hne hi)

/-- Proposition 7, with nonzero weight on any check of degree at least two. -/
theorem symmetric_maximizer (hL : ∀ a, Chan (L a) 2)
    (hj : ∃ r, 0 < P.ρ r ∧ 0 < P.j r)
    {u : Belief} (hu : SymmetricLaw u) (hv : SymmetricLaw (P.B L u))
    (h : ∀ w, SymmetricLaw w → P.J L w ≤ P.J L u) : P.B L u = u := by
  by_cases hn : u = o₀
  · subst u
    by_contra hne
    obtain ⟨m,hm⟩ := P.smallest_exists hj
    apply (P.leading_pos hm hne).not_ge
    refine le_of_tendsto (P.zero_bias_expansion L hL hm) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h _ (chord_symm hu hv ⟨hs.1.le,hs.2⟩))) (pow_nonneg hs.1.le _)
  · exact P.informative L hL hj hu hv h hn

/-- All positive-mass checks are unary. Both the functional and the
update are independent of the trial, even for an asymmetric channel. -/
theorem unary_exception (hj : ∀ r, 0 < P.ρ r → P.j r = 0) (u v : Belief) :
    P.J L u = P.J L v ∧ P.B L u = P.B L v := by
  have eq : P.feed u = P.feed v := by
    funext f
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : P.ρ r = 0
    · simp [hr]
    simp only [hj r (lt_of_le_of_ne (P.ρ.nn r) (Ne.symm hr)),unary_message]
  have tax0 (w) : P.tax w = 0 := by
    unfold tax Selection.Dist.E
    rw [sum_eq_zero,mul_zero]
    intro r _
    by_cases hr : P.ρ r = 0
    · simp [hr]
    simp [hj r (lt_of_le_of_ne (P.ρ.nn r) (Ne.symm hr))]
  simp only [J,tax0,energy,B,root,openSite,eq,and_self]

theorem unary_maximizer (hj : ∀ r, 0 < P.ρ r → P.j r = 0) :
    ∃ u, P.B L u = u ∧ ∀ v, P.J L v ≤ P.J L u :=
  ⟨P.B L o₀,(P.unary_exception L hj _ o₀).2,fun v => (P.unary_exception L hj v _).1.le⟩
end Scheme
end Codes.Density
