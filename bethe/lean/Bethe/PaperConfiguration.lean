module
public import Bethe.MatchLimits
public import Bethe.PaperTree

@[expose] public section
namespace Bethe.Paper
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W t : ℝ}


open GW

variable (D : Data W) (hc : 0 < c)

/-- Theorem 8, including both approximation statements. The same
maximizing message law and the same value work for every sequence.
The weights in the correction have their original law. -/
theorem prescribed [D.Positive] :
    ∃ (ξ : Law) (L : Net.Law c W),
      D.R c ξ = ξ.μ ∧ IsGreatest (D.levels c) (D.J c ξ) ∧
      Net.SameUnderlying hc L.μ (D.rooted hc).μ ∧ L.BP ∧ EdgeLaw D L ξ ∧
      L.objective = B hc (D.rooted hc).μ ∧
      B hc (D.rooted hc).μ + ((D.mean / 2 * ∫ w, log (1+w.val) ∂D.weights : ℝ) : EReal)
        = (D.J c ξ : EReal) ∧
      (∀ C, CM.Empirical C D → ∀ K : CM.Fields D, CM.MatchingLimits C K hc (D.J c ξ)) ∧
      (∀ {G : ℕ → Graph} (M : ∀ n, Model (G n)),
        (∀ n, (M n).c = c) → (∀ n, (M n).Marks W) →
        Net.WeakBalls M (D.rooted hc).μ hc D.cap → DegreeUI G →
        Tendsto (fun n => (M n).original) atTop (𝓝 (D.J c ξ))) := by
  obtain ⟨ξ,L,hξ,hm,hs,hb,hl,hmax,he⟩ := D.prescription hc
  have heq : B hc (D.rooted hc).μ = L.objective := (B_eq hc _).trans hmax.csSup_eq
  refine ⟨ξ,L,hξ,hm,hs,hb,hl,heq.symm,by rw [heq];exact he,?_,?_⟩
  · intro C hC K
    obtain ⟨η,_,hn,_,hp⟩ := hC.matching_formula K hc
    rwa [hm.unique hn]
  intro G M hp hw hg hi
  obtain ⟨η,_,hn,ht⟩ := D.prescribed_limit hc hp hw hg hi
  rwa [hm.unique hn]

/-- The two approximation statements in the mean-zero case. -/
theorem isolated (K : CM.Fields D) (hz : D.mean = 0) :
    let a := ∫ b, log (exp b.val+c) ∂K.kernel 0
    (∀ C, CM.Empirical C D → CM.MatchingLimits C K hc a) ∧
    (∀ {G : ℕ → Graph} (M : ∀ n, Model (G n)),
      (∀ n, (M n).c = c) → (∀ n, (M n).Marks W) →
      Net.WeakBalls M (Tree.ordinary hc (CM.isolated_bounded K)).μ hc D.cap → DegreeUI G →
      Tendsto (fun n => (M n).original) atTop (𝓝 a)) :=
  ⟨fun _ h => h.matching_zero K hc hz,fun _ => CM.isolated_original K hc⟩

end
end Bethe.Paper
