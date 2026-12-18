module
public import OnePool.Translate

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {X Y : Type} {k d m n : ℕ} {a b c : ℝ} {D : Fin k → Rate X}
  {L K : Rate X} {g : X → X → X} {C E : X → Prop}

variable [Fintype X] [DecidableEq X] {F : Finset X}

theorem conditional_on_fibre (e : X → Equiv.Perm X) (p : Selection.Dist X)
    (hu : ∀ x y, p x = p y) (hF : F.Nonempty) (he : ∀ x, C x ↔ x ∈ F)
    (hl : Block L a) (hi : ∀ z, Invariant (e z) L) {v : X → ℝ}
    (hv : Fibre (fun z => e z) C v) :
    L (fun w => weighted p entropy ((p : X → ℝ)*(v*w))) =
      p.E v * remaining (lottery hF) L := by
  obtain ⟨z,hz⟩ := translated e p hu hF he hv
  have hn := p.nonneg hv.1
  rw [remaining,hl.out_test _ entropy_ct,← hl.atom.left]
  refine Eq.trans ?_ (hi z (fun w => p.E v *
      weighted (lottery hF) entropy (((lottery hF) : X → ℝ)*w)))
  apply hl.eq
  intro w hw
  rw [← reindex_entropy (e z),← mul_assoc]
  have hs : (((p : X → ℝ)*v)*w) ∘ e z =
      p.E v • (((lottery hF) : X → ℝ) * (w ∘ e z)) := by
    rw [← smul_mul_assoc,← hz]
    rfl
  rw [hs,weighted_scale p entropy
    (mul_nonneg (lottery hF).nn (show 0 ≤ w ∘ e z from fun x => (hw _).1)) hn]
  exact congrArg (p.E v * ·) (weighted_indep _ _ _ _)

/-- Conditioning a uniform input on a noiseless report with translatable
    fibres gives exactly the entropy for a uniform word in the zero fibre. -/
theorem coset (e : X → Equiv.Perm X) (p : Selection.Dist X)
    (hu : ∀ x y, p x = p y) (hF : F.Nonempty) (he : ∀ x, C x ↔ x ∈ F)
    (hl : Block L a) (hi : ∀ z, Invariant (e z) L)
    (hk : Block K b) (hd : Identifies (fun z => e z) C K) :
    (L ⋆ₛ K) (fun u => weighted p entropy ((p : X → ℝ) * u)) = remaining (lottery hF) L := by
  rw [hl.exchange hk]
  refine Eq.trans (hd _ (fun v => p.E v * remaining (lottery hF) L)
    (fun _ hv => conditional_on_fibre e p hu hF he hl hi hv)) ?_
  rw [hk.atom.right,hk.mean_lik,one_mul]


end
end OnePool
