import GroundLimit

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

def optimum (p : ℕ) (d : ℝ≥0) (N : ℕ) :=
  randomLength (d*N) (bondLaw N p) (fun xs => (maxXOR xs:ℝ))

theorem optimum_game (p : ℕ) {d : ℝ≥0} (hd : 0 < d) :
    Tendsto (fun n => optimum p d n/n) atTop (𝓝 (satValue p d)) := by
  refine (((energy_game p hd).const_add (d:ℝ)).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : extensive p d n = 2*optimum p d n - d*n := by
    have hh : best = (fun xs : List (Counts.Bond Spin n p) => 2*(maxXOR xs:ℝ) - xs.length) :=
      funext solution_eq
    unfold extensive optimum randomLength
    simp_rw [hh,samp_sub,samp_mul,samp_len]
    rw [integral_sub (((xor_regular n p).integrable _ _).const_mul 2)
      (poisson_integrable_count _),integral_const_mul,poisson_mean,
      NNReal.coe_mul,NNReal.coe_natCast]
  rw [he]
  have h : (0:ℝ) < n := by positivity
  field_simp
  ring

#print axioms optimum_game

variable {α : Type} [Fintype α] {G : List α → ℝ} {B : ℝ}

def BoundedChanges (G : List α → ℝ) (B : ℝ) :=
  ∀ (xs : List α) (a : α) (ys : List α), |G (xs++a::ys) - G (xs++ys)| ≤ B

omit [Fintype α] in
lemma changes (h : Regular G B) : BoundedChanges G B := by
  intro xs a ys
  rw [h.order (List.perm_middle (a:=a) (l₁:=xs) (l₂:=ys))]
  exact h.cost _ _

omit [Fintype α] in
lemma BoundedChanges.head (h : BoundedChanges G B) (a : α) :
    BoundedChanges (fun xs => G (a::xs)) B :=
  fun xs b ys => h (a::xs) b ys

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
