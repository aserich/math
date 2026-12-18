module
public import OnePool.Dense

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

theorem tensor_atoms {X : Type} {E : Fin k → Eval X} (ha : ∀ i, Atomic (E i)) :
    Atomic (tensor E) := by
  induction k with
  | zero => exact point_atom Fin.elim0
  | succ k ih =>
    have hh := ih (E := Fin.tail E) fun i => ha i.succ
    exact ((ha 0).jointEval hh).comp (fun v => Fin.cons (α := fun _ : Fin (k+1) => X) v.1 v.2)

variable [Fintype Q] {W : Rate (Config Q k)} {μ ν : Fin k → Trial Q}

theorem finite_test (l : Block W b) (ha : ∀ i, Atomic (av (μ i))) (i : Fin k) :
    Block (message W μ i) b := by
  have hh : Atomic (inputs μ) := tensor_atoms ha
  exact ⟨message_chan l.toChan μ i,
    hh.seq (U := fun u => testAt W u i) (fun u => (l.slice u i).atom),
    fun he => hh.mono fun u => (l.slice u i).ord he⟩

/-- Replacing one coordinate in the factor tensor evaluates exactly
    the corresponding term of the price. -/
theorem replace_one (l : Chan W b) (μ : Fin k → Trial Q) (i : Fin k) (ν : Trial Q) :
    H W (Function.update μ i ν) = av ν (gain (message W μ i)) := by
  rw [message_gain l]
  unfold H inputs
  have he : (fun j => av (Function.update μ i ν j)) =
      Function.update (fun j => av (μ j)) i (av ν) := by
    funext j
    by_cases h : j=i <;> simp [h]
  rw [he,tensor_update (fun i => av_mean (μ i)) (av_mean ν) (edge_ct l.toRegular)]

def Tangent (W : Rate (Config Q k)) (tag : Fin k → Y) :=
  ∀ μ ν : Fin k → Trial Q, Aligned tag μ → Aligned tag ν →
    (∑ i, H W (Function.update μ i (ν i))) ≤ H W ν + ((k:ℝ)-1)*H W μ

theorem price_support (l : Chan M.factor b) (h : Tangent M.factor tag) (hm : Aligned tag μ) :
    SupportsAt M tag (message M.factor μ) (((k:ℝ)-1)*H M.factor μ) := by
  intro ν hn
  simp only [price,← replace_one l]
  exact h μ ν hm hn

theorem value (M : Model S Q k) (μ : Fin k → Trial Q) :
    J M (stage Q k 1) μ = F M (message M.factor μ) - ((k:ℝ)-1)*H M.factor μ := by
  have he : sent M (stage Q k 1) μ = message M.factor μ := by
    funext i
    simp [sent,stage]
  rw [J,he]
  simp [stage]


end
end OnePool
