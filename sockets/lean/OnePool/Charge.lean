module
public import OnePool.Messages

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

def correction (x : Belief) (j : ℕ) :=
  ((j:ℝ)-1)*parityEntropy x j - j*parityEntropy x (j-1)

theorem by_degree (w : Fin k → Fin m) (f : Fin m → ℝ) :
    (∑ j, f (w j)) = ∑ r, (atCheck w r).card * f r := by
  rw [← sum_fiberwise univ w]
  refine sum_congr rfl fun r _ => ?_
  change (∑ j ∈ atCheck w r, f (w j)) = _
  rw [sum_congr rfl (show ∀ j ∈ atCheck w r, f (w j) = f r from
    fun _ hj => congrArg f (check_mem.mp hj)),sum_const,nsmul_eq_mul]

theorem total_check (hp : ∀ i, P.fac i = hard (atCheck P.check i)) (x : Belief) :
    (∑ r, correction x (atCheck P.check r).card) =
      (∑ r, H (P.fac r) (common k x)) - (∑ r, known (joint P.priorAt) (P.fac r)) +
      ((∑ j, known (P.priorAt j) (message (P.fac (P.check j)) (common k x) j)) -
        ∑ j, H (P.fac (P.check j)) (common k x)) := by
  have hm (j : Fin k) : known (P.priorAt j) (message (P.fac (P.check j)) (common k x) j) =
      log 2 - parityEntropy x ((atCheck P.check (P.check j)).card - 1) := by
    rw [hp, single_div (check_mem.mpr rfl)]
  simp only [hm]
  simp only [hp,hard_known,check_div]
  rw [by_degree P.check (fun r => log 2 - parityEntropy x ((atCheck P.check r).card-1)),
    by_degree P.check (fun r => log 2 - parityEntropy x (atCheck P.check r).card),
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold correction;ring

/-- Site entropies and check corrections in nats per variable. -/
def functional (P : Profile Bool Unit d m k) (x : Belief) :=
  ((∑ i, remaining (P.prior i) (P.root 1 (common k x) i)) +
    ∑ r, correction x (atCheck P.check r).card) / d

/-- Parity makes the conditional check costs independent of the bit
    law. Thus even the off-fixed-point charge identity needs no mean constraint. -/
theorem cancel (l : P.Good b) (hp : ∀ i, P.fac i = hard (atCheck P.check i)) (x : Belief) :
    functional P x = P.offset 1 + P.value 1 (common k x) := by
  rw [functional,l.root_entropy ⟨zero_le_one,le_rfl⟩,total_check hp,
    Profile.offset,Profile.priorEntropy,Profile.value,Profile.worth]
  ring

theorem parity_formula [NeZero d] (l : P.Good b) (hp : ∀ i, P.fac i = hard (atCheck P.check i)) :
    ∃ x : Belief, P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y ≤ functional P x) ∧
      Tendsto P.posteriorEntropy atTop (𝓝 (functional P x)) := by
  obtain ⟨x,he,hu,ht⟩ := selected l (hard_tangent l hp)
  refine ⟨x,he,fun y => ?_,?_⟩
  · rw [cancel l hp,cancel l hp]
    exact add_le_add_right (hu y) _
  rwa [cancel l hp]


end
end OnePool
