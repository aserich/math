module
public import Extremes.Bits

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))}
  {X : Type} [TopologicalSpace X] {D : Fin k → Eval X}
  {w : Fin k → X → ℝ}

def check (θ : ℝ) (w : Fin k → X → ℝ) (S : Finset (Fin k)) (x : Fin k → X) :=
  1 + θ * ∏ i ∈ S, w i (x i)

def interactionRate (θ : ℝ) (B : Finset (Finset (Fin k))) (z : Fin k → Bool) :=
  ∏ S ∈ B, check θ (fun _ => spin) S z

theorem check_ct (θ : ℝ) (hc : ∀ i, Continuous (w i)) (S : Finset (Fin k)) :
    Continuous (check θ w S) :=
  continuous_const.add (continuous_const.mul (many_ct hc S))

omit [TopologicalSpace X] in
theorem check_reads (θ : ℝ) (w : Fin k → X → ℝ) (S : Finset (Fin k)) :
    Reads S (check θ w S) :=
  (many_reads w S).map (fun y => 1+θ*y)

omit [TopologicalSpace X] in
theorem check_range (h : 0 ≤ θ) (hw : ∀ i x, |w i x| ≤ 1) (S : Finset (Fin k)) (x : Fin k → X) :
    check θ w S x ∈ Set.Icc (1-θ) (1+θ) := by
  have ha : |∏ i ∈ S, w i (x i)| ≤ 1 := by
    rw [abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hw i (x i))
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 h
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 h
  unfold check
  constructor <;> linarith

theorem table_pos (h : θ ∈ Set.Ico (0:ℝ) 1) (B : Finset (Finset (Fin k))) (z : Fin k → Bool) :
    0 < interactionRate θ B z :=
  prod_pos fun S _ => lt_of_lt_of_le (sub_pos.mpr h.2)
    (check_range (w := fun _ => spin) h.1 (fun _ i => (spin_abs i).le) S z).1

theorem check_mean (h : ∀ i, Mean (D i)) (hc : ∀ i, Continuous (w i))
    (θ : ℝ) (S : Finset (Fin k)) :
    tensor D (check θ w S) = 1 + θ * ∏ i ∈ S, D i (w i) := by
  have m := tensor_mean h
  unfold check
  erw [m.add continuous_const (continuous_const.mul (many_ct hc S)),m.const,m.left θ (many_ct hc S),
    many_eval h hc]

theorem table_multi (hd : Apart B) (θ : ℝ) (u : Fin k → Dist Bool) :
    multi (interactionRate θ B) u = ∏ S ∈ B, check θ (fun _ => mag) S u := by
  let w : Fin k → Bool → ℝ := fun _ => spin
  have c : ∀ i, Continuous (w i) := fun _ => continuous_of_discreteTopology
  have h : ∀ i, Mean ((fun i => (u i).E) i) := fun i => (u i).E_mean
  unfold interactionRate
  erw [← tensor_bits,groups_mean h hd (fun S _ => check_ct θ c S)
    (fun S _ => check_reads θ w S)]
  apply prod_congr rfl
  intro S _
  rw [check_mean h c]
  simp only [w,mag_mean,check]

theorem table_slice (hd : Apart B) (θ : ℝ) (u : Fin k → Dist Bool) (j : Fin k) (c : Bool) :
    slice (interactionRate θ B) u j c =
      ∏ S ∈ B, check θ (fun i p => if i = j then spin c else mag p) S u := by
  rw [slice,table_multi hd]
  refine prod_congr rfl fun S _ => congrArg (fun y => 1+θ*y) <| prod_congr rfl fun i _ => ?_
  by_cases e : i = j <;> simp [e,mag_atom]

end
end Selection.Extremes
