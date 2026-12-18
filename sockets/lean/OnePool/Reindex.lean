module
public import OnePool.Invariance

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
  {X Z : Type} {L K : Rate X} {g : X → X}

variable [Fintype X]

def permute (g : Equiv.Perm X) (p : Selection.Dist X) : Selection.Dist X :=
  ⟨fun i => p (g i),fun i => p.nn (g i),(Equiv.sum_comp g p).trans p.one⟩

theorem permute_ct (g : Equiv.Perm X) : Continuous (permute g) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => Selection.Dist.continuous_apply (g i)

theorem permute_entropy (g : Equiv.Perm X) (p : Selection.Dist X) :
    entropy (permute g p) = entropy p :=
  congrArg Neg.neg (Equiv.sum_comp g (fun i => p i * log (p i)))

theorem reindex_weight (g : Equiv.Perm X) (p : Selection.Dist X)
    (f : Selection.Dist X → ℝ) (u : X → ℝ) :
    weighted p f (u ∘ g) = weighted p (f ∘ permute g) u := by
  have he : total (cone (u ∘ g)) = total (cone u) := Equiv.sum_comp g (cone u)
  unfold weighted
  rw [he]
  rcases (total_nn (cone_nn u)).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  refine congrArg (total (cone u) * ·) (congrArg f (Selection.Dist.ext fun i => ?_))
  change posterior p (cone (u ∘ g)) i = posterior p (cone u) (g i)
  rw [post_apply p (cone_nn _) (he.trans_gt h),post_apply p (cone_nn _) h,he]
  rfl

theorem reindex_entropy (g : Equiv.Perm X) (p : Selection.Dist X) (u : X → ℝ) :
    weighted p entropy (u ∘ g) = weighted p entropy u := by
  rw [reindex_weight g,show entropy ∘ permute g = entropy from funext (permute_entropy g)]

def flip : Equiv.Perm Bool :=
  Function.Involutive.toPerm complement (by intro x; cases x <;> rfl)

/-- Complementary posteriors have the same distribution. -/
def SymmetricLaw (μ : Belief) :=
  ∀ f : Bias → ℝ, Continuous f → av μ (f ∘ permute flip) = av μ f

theorem symmetric_output {A : Rate Bool} (ha : Chan A b) (hi : Invariant complement A) :
    SymmetricLaw (out fair A) := by
  intro f hf
  rw [ha.out_test fair (hf.comp (permute_ct _)),ha.out_test fair hf]
  refine Eq.trans ?_ (hi fun v => weighted fair f ((fair : Bool → ℝ) * v))
  refine congrArg A (funext fun v => ?_)
  rw [← reindex_weight]
  rfl


end
end OnePool
