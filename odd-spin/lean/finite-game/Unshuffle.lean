import Reorder

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace CSP

open Counts Bulk Fusion

variable {κ : Type} {p n : ℕ}

def unpack (e : Bond (κ × Order p) n p) : Bond κ n p :=
  (e.1.1,e.2 ∘ e.1.2)

lemma pressure_unpack (F : Table κ p) (xs : List (Bond (κ × Order p) n p)) :
    pressureList (shuffle F) xs = pressureList F (xs.map unpack) := by
  simp only [pressureList, List.map_map]; rfl

variable [Fintype κ] [Nonempty κ]

lemma uniform_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (g : A × B → ℝ) : FiniteLaw.uniform.expect g =
      FiniteLaw.uniform.expect (fun a => FiniteLaw.uniform.expect (fun b => g (a,b))) := by
  simp only [FiniteLaw.expect_uniform,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
    ← Finset.sum_div]
  ring

lemma unpack_one (g : Bond κ n p → ℝ) :
    (Counts.bondLaw n p).expect (fun e => g (unpack e)) = (Counts.bondLaw n p).expect g := by
  simp only [Counts.bondLaw,FiniteLaw.expect_bind]
  rw [uniform_pair (A := κ) (B := Order p)]
  refine FiniteLaw.expect_congr _ fun a => ?_
  refine Eq.trans ?_ ((FiniteLaw.uniform : FiniteLaw (Order p)).expect_const
    (FiniteLaw.uniform.expect (fun b => g (a,b))))
  refine FiniteLaw.expect_congr _ fun π => ?_
  rw [FiniteLaw.expect_uniform,FiniteLaw.expect_uniform]
  exact congrArg (fun x : ℝ => x / (Fintype.card (Fin (p+1) → Site n) : ℝ))
    (Equiv.sum_comp (π.symm.arrowCongr (Equiv.refl (Site n))) (fun b => g (a,b)))

lemma unpack_iid (k : ℕ) (g : List (Bond κ n p) → ℝ) :
    sampling (Counts.bondLaw n p) k (fun xs => g (xs.map unpack)) = sampling (Counts.bondLaw n p) k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [sampling,sampling]
    refine Eq.trans ?_ (unpack_one (fun e => sampling (Counts.bondLaw n p) k (fun xs => g (e::xs))))
    refine FiniteLaw.expect_congr _ fun a => ?_
    exact ih (fun xs => g (unpack a::xs))

theorem pressure_shuffle (d : ℝ≥0) (F : Table κ p) (n : ℕ) :
    poissonGraph d (shuffle F) n = poissonGraph d F n := by
  unfold poissonGraph randomLength
  simp_rw [funext (pressure_unpack (n:=n) F), unpack_iid]

theorem literal_formula (F : Table κ p) {d : ℝ≥0} (hd : 0 < d) :
    let T := trialTable F
    Tendsto (upperValue d T) atTop (𝓝 (gameValue d T)) ∧
    IsLeast (Stationary.values d T) (gameValue d T) ∧
    Tendsto (fun n => poissonGraph d (signed F) n / n) atTop (𝓝 (gameValue d T)) := by
  obtain ⟨hl,hr⟩ := poisson_formula hd (shuffled (signed F)) (unary_reversal F)
  refine ⟨hl,Stationary.stationary_formula hd (shuffled _) (unary_reversal F),?_⟩
  simp_rw [pressure_shuffle] at hr
  exact hr

#print axioms literal_formula

end CSP


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
