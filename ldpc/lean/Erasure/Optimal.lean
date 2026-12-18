module
public import Erasure.Block

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}
variable {g : Decode n d} {e : Prop}

abbrev Policy (n k d : ℕ) := Matching n k → Decode n d

def symbolLoss (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability)
    (u : Policy n k d) :=
  mean k d n h (fun σ s => decoderRisk v w σ s (u σ) mistakes) / n / d

def blockLoss (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability)
    (u : Policy n k d) :=
  mean k d n h (fun σ s => decoderRisk v w σ s (u σ) miss)

theorem mean_rule (h : ε ∈ Probability) {F G : Matching n k → Mask n d → ℝ}
    (hu : ∀ σ s, Falls e (F σ s) (G σ s)) : Falls e (mean k d n h F) (mean k d n h G) :=
  ⟨Selection.Dist.mono _ fun σ => Selection.Dist.mono _ fun s => (hu σ s).1,
    fun he => congrArg (mean k d n h) (funext fun σ => funext fun s => (hu σ s).2 he)⟩

theorem bit_control (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (u : Policy n k d) :
    Falls (∀ σ, inside v w σ (u σ)) (bitError v w h n) (symbolLoss v w h u) := by
  let F := fun (σ : Matching n k) s => freeCount v w σ s / 2
  let G := fun σ s => decoderRisk v w σ s (u σ) mistakes
  have he : bitError v w h n = mean k d n h F / n / d := by
    simp only [bitError,mean,F,Selection.Dist.div]
    ring
  have ht : Falls (∀ σ, inside v w σ (u σ)) (mean k d n h F) (mean k d n h G) :=
    mean_rule h fun σ s =>
      ⟨(decoder_bounds v w σ s (u σ)).1.1,fun hi => (decoder_bounds v w σ s (u σ)).1.2 (hi σ)⟩
  rw [he]
  exact ⟨div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht.1 (by positivity)) (by positivity),
    fun hi => by rw [ht.2 hi];rfl⟩

theorem block_control (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (u : Policy n k d) :
    Falls (∀ σ, inside v w σ (u σ)) (blockError v w h n) (blockLoss v w h u) :=
  mean_rule (F := fail v w) (G := fun σ s => decoderRisk v w σ s (u σ) miss) h fun σ s =>
    ⟨(decoder_bounds v w σ s (u σ)).2.1,fun hi => (decoder_bounds v w σ s (u σ)).2.2 (hi σ)⟩

theorem optimal (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :
    (∀ g : Policy n k d, bitError v w h n ≤ symbolLoss v w h g ∧
      blockError v w h n ≤ blockLoss v w h g) ∧
    ∃ g : Policy n k d, bitError v w h n = symbolLoss v w h g ∧
      blockError v w h n = blockLoss v w h g := by
  refine ⟨fun g => ⟨(bit_control v w h g).1,(block_control v w h g).1⟩,?_⟩
  choose g hg using fun σ : Matching n k => choose_inside v w σ
  exact ⟨g,(bit_control v w h g).2 hg,(block_control v w h g).2 hg⟩


end
end OnePool.Erasure
