module

public import OddSpin.HjTerminal

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

abbrev Step := ℝ × Loading
def cascade : List Step → (V3 → ℝ) → V3 → ℝ
  | [], F => F
  | a::l,F => backward a.1 a.2 (cascade l F)

def cost (l : List Step) (i : Fin 3) : ℝ :=
  (l.map (fun a => a.1*(varRow (a.2 i):ℝ)/2)).sum

def totalV (l : List Step) (i : Fin 3) : ℝ≥0 := (l.map (fun a => varRow (a.2 i))).sum

variable {F : V3 → ℝ} {d : ℝ}

theorem cascade_calm (hf : Calm F) (l : List Step) : Calm (cascade l F) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact ih.backward a.2 a.1

theorem affine_cascade (hf : Calm F) (i : Fin 3) (hl : ∀ x, d+x i ≤ F x)
    (l : List Step) (hm : ∀ a ∈ l, 0 ≤ a.1) (x : V3) :
    d+cost l i+x i ≤ cascade l F x := by
  induction l generalizing x with
  | nil => simpa [cost,cascade] using hl x
  | cons a l ih =>
    have hh : ∀ c ∈ l, 0 ≤ c.1 := fun c h => hm c (by simp [h])
    have h := affine_lower (cascade_calm hf l) a.2 i (ih hh) (hm a List.mem_cons_self) x
    simp only [cost,List.map_cons,List.sum_cons,cascade] at h ⊢
    linarith

theorem heat_cascade (hf : Calm F) (i : Fin 3) (hl : ∀ x, d + log (cosh (x i)) ≤ F x)
    (l : List Step) (x : V3) : d+heat (totalV l i) (x i) ≤ cascade l F x := by
  induction l generalizing x with
  | nil => simpa [totalV,cascade,heat_zero] using hl x
  | cons a l ih =>
    simpa only [cascade,totalV,List.map_cons,List.sum_cons] using
      (heat_lower (cascade_calm hf l) a.2 i ih a.1 x)

variable {K : ℕ}
abbrev Stack (K : ℕ) := Fin K → Loading
def exponentK (j : Fin K) := (j.val:ℝ)/(K:ℝ)
def levels (C : Stack K) := List.ofFn (fun j => (exponentK j,C j))
def finish (C : Stack K) : V3 := fun i => (totalV (levels C) i:ℝ)/2
def psi (b : ℝ) (C : Stack K) :=
  -cascade (levels C) (terminal b (finish C)) 0

theorem levels_nn (C : Stack K) : ∀ a ∈ levels C, (0:ℝ) ≤ a.1 := by
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  simp only [exponentK]; positivity

theorem psi_pure (b : ℝ) (C : Stack K) (i : Fin 3) :
    psi b C ≤ priorLog b - axisBias b i + log 2 + (finish C i - cost (levels C) i) := by
  have he := affine_cascade (calm_terminal b (finish C)) i
    (pure_lower b (finish C) i) (levels C) (levels_nn _) 0
  unfold psi; simp only [Pi.zero_apply] at he; linarith

theorem psi_heat (b : ℝ) (C : Stack K) :
    psi b C ≤ priorLog b + g (finish C 2) := by
  have he := heat_cascade (calm_terminal b (finish C)) 2
    (fun x => axis_lower b (finish C) x 2) (levels C) 0
  have hz : axisBias b 2 = 0 := by norm_num [axisBias]
  rw [Pi.zero_apply,hz,heat_g] at he
  unfold psi finish at *
  linarith

end
end OddSpin.HJ

