module
public import OnePool.Reindex

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

structure Binary (P : Profile Bool Unit d m k) (b : ℝ) : Prop where
  good : P.Good b
  uniform : ∀ i, P.prior i = fair
  exact : ∀ r, P.fac r = hard (atCheck P.check r)
  exchange : ∀ i, Invariant complement (P.obs i)

theorem Binary.incoming (h : Binary P b) (μ : Fin k → Belief) (j : Fin k) :
    Invariant complement (P.received 1 μ j) := by
  intro f
  refine (routes P.tag j).eq fun i => ?_
  have hi : P.factors 1 μ i = message (hard (atCheck P.check (P.check i))) μ i := by
    simp [Profile.factors,h.exact]
  rw [hi]
  exact hard_invariant (check_mem.mpr rfl) μ f

theorem Binary.hole (h : Binary P b) (μ : Fin k → Belief) (j : Fin k) :
    SymmetricLaw (P.without 1 μ j) := by
  let i := P.home j
  let D := keepFor P.home (P.received 1 μ) i
  have hh (r) : Invariant complement (omitAt D j r) := by
    by_cases hr : r=j
    · rw [hr,omitAt,Function.update_self]
      exact blank_invariant _
    rw [omitAt,Function.update_of_ne hr]
    unfold D keepFor
    split
    · exact h.incoming μ r
    exact blank_invariant _
  have hx := keep_chan P.home h.good.ge (h.good.feeds
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) μ) i
  have hc := (h.good.obs i).both (stack_chan h.good.ge (omit_chan h.good.ge hx j))
  change SymmetricLaw (Sockets.hole (P.prior i) (P.obs i) D j)
  rw [h.uniform]
  exact symmetric_output hc ((h.exchange i).both (stack_invariant hh))

theorem Binary.update (h : Binary P b) (μ : Fin k → Belief) (j : Fin k) :
    SymmetricLaw (P.step 1 μ j) := by
  intro f hf
  rw [Profile.step,lawSum_av _ _ _ (hf.comp (permute_ct _)),lawSum_av _ _ _ hf]
  exact (routes P.tag j).eq fun i => h.hole μ i f hf

theorem symmetric_selection [NeZero d] [NeZero k] (h : Binary P b) :
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y ≤ functional P x) ∧
      Tendsto P.posteriorEntropy atTop (𝓝 (functional P x)) := by
  obtain ⟨x,he,hu,ht⟩ := parity_formula h.good h.exact
  have hs := h.update (common k x) 0
  rw [he] at hs
  exact ⟨x,hs,he,hu,ht⟩


end
end OnePool
