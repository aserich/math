module
public import Bethe.MatchWeights
public import Bethe.OrdinaryRDE

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


open Bethe.GW Bethe.Tree
variable {W c : ℝ} {D : Data W} {C : ℕ → Config} {K : Fields D} {hc : 0 < c} {a : ℝ}

/-- The probability and mean limits with a uniformly sampled perfect
matching of the stubs, followed by independent marks on sites and pairs. -/
def MatchingLimits (C : ℕ → Config) (K : Fields D) (hc : 0 < c) (a : ℝ) :=
  Tendsto (fun n => ∫ x, |(C n).original hc x - a| ∂(C n).matchedLaw K) atTop (𝓝 0) ∧
  ∀ ε > (0:ℝ), Tendsto (fun n => ((C n).matchedLaw K).real
    {x | ε ≤ |(C n).original hc x - a|}) atTop (𝓝 0)

theorem InMean.matching (h : InMean C K hc a) : MatchingLimits C K hc a := by
  constructor
  · refine h.congr (fun n => ?_)
    have hm := (C n).matched K
    have hg : Measurable (fun x : (C n).Unordered W => |(C n).original hc x - a|) :=
      continuous_abs.measurable.comp (((C n).original_meas hc).sub_const a)
    rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]
    simp only [Config.original_eq]
  intro ε hε
  refine (h.prob ε hε).congr (fun n => ?_)
  have hg : MeasurableSet {x : (C n).Unordered W | ε ≤ |(C n).original hc x - a|} :=
    measurableSet_le (measurable_const (a:=ε)) (continuous_abs.measurable.comp (((C n).original_meas (W:=W) hc).sub_const a))
  rw [← ((C n).matched K).measureReal_preimage hg.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage,Set.mem_ofPred,Config.original_eq]

theorem Empirical.matching_formula [D.Positive] (h : Empirical C D) (K : Fields D) (hc : 0 < c) :
    ∃ ξ : Law, D.R c ξ = ξ.μ ∧ IsGreatest (D.levels c) (D.J c ξ) ∧
      (D.rooted hc).bethe + (D.correction:EReal) = (D.J c ξ:EReal) ∧
      MatchingLimits C K hc (D.J c ξ) := by
  obtain ⟨ξ,he,hm,hb,hl,_⟩ := D.configuration h K hc
  exact ⟨ξ,he,hm,hb,hl.matching⟩

theorem Empirical.matching_zero (h : Empirical C D) (K : Fields D) (hc : 0 < c) (hd : D.mean = 0) :
    MatchingLimits C K hc (∫ b, log (exp b.val+c) ∂K.kernel 0) :=
  (h.zero_limit K hc hd).1.matching

theorem isolated_original {G : ℕ → Graph} {M : ∀ n, Model (G n)}
    (K : Fields D) (hc : 0 < c) (hp : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W)
    (h : Net.WeakBalls M (ordinary hc (isolated_bounded K)).μ hc D.cap) (hi : DegreeUI G) :
    Tendsto (fun n => (M n).original) atTop (𝓝 (∫ b, log (exp b.val+c) ∂K.kernel 0)) := by
  have ht := ((ordinary_iff hc (isolated_bounded K)).mp h).sequence hp hb (isolated_bounded K)
  exact isolated_sequence K ht (by simpa only [Tree.UI,DegreeUI,Model.graph_high] using hi)

end
end Bethe.CM
