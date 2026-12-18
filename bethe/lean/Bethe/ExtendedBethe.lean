module
public import Bethe.ExtendedIntegral

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


/-- The displayed binary functional with the edge integral in [-∞,0].
In particular a divergent series of negative contributions is never
handled as a zero Bochner integral. -/
def extended (T : Tree) (c : ℝ) (x : T.V → ℝ) :=
  extendedPair T.μ (T.vertex c x) (T.star (T.edge c x))

theorem Trial.star_le (hx : T.Trial c x) (hc : 0 < c) (v : T.V) :
    T.star (T.edge c x) v ≤ 0 := sum_nonpos fun i _ => hx.edge_le hc v i

theorem Trial.extended_eq (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W)
    (hi : Integrable (T.star (T.edge c x)) T.μ) :
    T.extended c x = (T.value c x : EReal) := by
  unfold value utility
  rw [extended,extendedPair_real _ hi (hx.star_le hc),
    integral_add (hx.vertex_int hc hW) (hi.div_const 2),integral_div]

theorem Trial.extended_bot (hx : T.Trial c x) (hc : 0 < c)
    (hi : ¬ Integrable (T.star (T.edge c x)) T.μ) :
    T.extended c x = ⊥ :=
  extendedPair_bottom _ (T.mstar (hx.edge_m hc)) (hx.star_le hc) hi

theorem Trial.edgeLoss_eq (hx : T.Trial c x) (hc : 0 < c) :
    edgeLoss T.μ (T.star (T.edge c x)) =
      ⨆ d, edgeLoss T.μ ((T.cut d).star ((T.cut d).edge c x)) := by
  let g (d : ℕ) (v : T.V) := ENNReal.ofReal (-((T.cut d).star ((T.cut d).edge c x) v/2))
  have hm (d : ℕ) : Measurable (g d) :=
    ((((T.cut d).mstar ((hx.cut d).edge_m hc)).div_const _).neg).ennreal_ofReal
  have ha : Monotone g := by
    intro i j h v
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonpos (f:=T.edge c x v) (T.cut_mono h v)
        (fun k _ _ => hx.edge_le hc v k)) (by norm_num : (0:ℝ) ≤ 2)))
  refine Eq.trans ?_ (lintegral_iSup (μ:=T.μ) hm ha)
  apply lintegral_congr
  intro v
  obtain ⟨i,hi⟩ := (T.cut_eventual v).exists
  have hh (i : ℕ) (hi : (T.cut i).ports v = T.ports v) :
      g i v = ENNReal.ofReal (-(T.star (T.edge c x) v/2)) := by
    change ENNReal.ofReal (-((∑ k ∈ (T.cut i).ports v, T.edge c x v k)/2)) = _
    rw [hi];rfl
  refine le_antisymm ((hh i hi).symm.trans_le (le_iSup (fun j => g j v) i))
    (iSup_le fun j => ?_)
  obtain ⟨k,hk,hjk⟩ := ((T.cut_eventual v).and (eventually_ge_atTop j)).exists
  exact (ha hjk v).trans_eq (hh k hk)

/-- The cutoff ordering used in the compactness proof is exactly the
lower cut of the extended integral for every trial, including infinite mean. -/
theorem Trial.extended_level (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) :
    T.Achieves c x s ↔ (s : EReal) ≤ T.extended c x := by
  have he (d : ℕ) : s ≤ (T.cut d).value c x ↔
      s ≤ (∫ v, T.vertex c x v ∂T.μ) ∧
        edgeLoss T.μ ((T.cut d).star ((T.cut d).edge c x)) ≤
          ENNReal.ofReal ((∫ v, T.vertex c x v ∂T.μ)-s) := by
    rw [← EReal.coe_le_coe_iff,← (hx.cut d).extended_eq hc (T.cut_bounded hW _)
      ((hx.cut d).edge_int hc (T.cut_bounded hW _) (T.cut_cap d).finite)]
    exact extendedPair_level _ _ _ _
  rw [extended,extendedPair_level,hx.edgeLoss_eq hc,iSup_le_iff]
  exact ⟨fun h => ⟨((he 0).mp (h 0)).1,fun d => ((he d).mp (h d)).2⟩,
    fun h d => (he d).mpr ⟨h.1,h.2 d⟩⟩

theorem Trial.extended_le (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) :
    T.extended c x ≤ (T.bethe c : EReal) := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real h
  rw [bethe_eq hc hW] at hs
  exact (not_le.mpr (EReal.coe_lt_coe_iff.mp hs))
    (((hx.extended_level hc hW).mpr hs'.le).le hx hc hW)

theorem Trial.extended_max (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) :
    T.extended c x = (T.bethe c : EReal) ↔ T.Wins c x := by
  rw [le_antisymm_iff,and_iff_right (hx.extended_le hc hW),← hx.extended_level hc hW,
    bethe_eq hc hW,Wins,and_iff_right hx]

end
end Bethe.Tree
