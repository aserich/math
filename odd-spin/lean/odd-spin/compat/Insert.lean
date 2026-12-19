-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Secant

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


variable {p : ℕ}

def join {X : Type} (j : Fin (p+1)) (a : X) (v : Fin p → X) : Fin (p+1) → X :=
  j.insertNth (α := fun _ => X) a v

@[simp] lemma join_head {X : Type} (j : Fin (p+1)) (a : X) (v : Fin p → X) :
    join j a v j = a := Fin.insertNth_apply_same (α := fun _ => X) j a v

@[simp] lemma join_tail {X : Type} (j : Fin (p+1)) (a : X) (v : Fin p → X) (i : Fin p) :
    join j a v (j.succAbove i) = v i := Fin.insertNth_apply_succAbove (α := fun _ => X) j a v i

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [T1Space X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Type} [Fintype Ω] {α : Fin p → Type} [∀ i,Fintype (α i)]

lemma insert_integral (j : Fin (p+1))
    (P : FiniteLaw Ω) (Q : (i : Fin p) → FiniteLaw (α i))
    (x : Ω → X) (y : (i : Fin p) → α i → X)
    (f : (Fin (p+1) → X) → ℝ) (hf : Continuous f) {B : ℝ} (hb : ∀ a, |f a| ≤ B) :
    (∫ a, f a ∂Measure.pi (fun i =>
       (join j (P.asProbability x) (fun k => (Q k).asProbability (y k)) i).toMeasure)) =
    P.expect (fun a => (FiniteLaw.pi Q).expect
      (fun b => f (join j (x a) (fun k => y k (b k))))) := by
  let μ := fun i =>
    (join j (P.asProbability x) (fun k => (Q k).asProbability (y k)) i).toMeasure
  have he := integral_slice f hf hb μ j
  simp only [μ,join_head,join_tail,site] at he
  rw [he,FiniteLaw.integral_pi_asProbability]
  simp only [row,FiniteLaw.integral_asProbability]
  exact FiniteLaw.expect_comm _ _ _



def lastCost (θ : Interaction (p+1)) (j : Fin (p+1)) (s : Spin) (v : Fin p → ℝ) :=
  (FiniteLaw.pi (fun i => qLaw (v i))).logMean 1 (fun t => θ (join j s t))

lemma last_bound (θ : Interaction (p+1)) (j : Fin (p+1)) (s : Spin) (v : Fin p → ℝ)
    {B : ℝ} (hb : ∀ t, |θ t| ≤ B) :
    |lastCost θ j s v| ≤ B := by
  let Q := FiniteLaw.pi (fun i => qLaw (v i))
  have h := Q.logMean_stability (m := 1) zero_lt_one
    (f := fun t => θ (join j s t)) (g := fun _ => 0) (c := B)
    (fun t => by simpa only [sub_zero] using hb (join j s t))
  rw [FiniteLaw.logMean_const _ one_ne_zero,sub_zero] at h
  exact h

lemma last_exp (θ : Interaction (p+1)) (j : Fin (p+1)) (s : Spin) (v : Fin p → ℝ) :
    Real.exp (lastCost θ j s v) =
      (FiniteLaw.pi (fun i => qLaw (v i))).expect (fun t => Real.exp (θ (join j s t))) := by
  unfold lastCost FiniteLaw.logMean
  rw [div_one, Real.exp_log (FiniteLaw.expMoment_pos ..)]
  simp only [FiniteLaw.expMoment,one_mul]

lemma last_mean (P : FiniteLaw Ω) (V : Ω → Spin)
    (θ : Interaction (p+1)) (j : Fin (p+1)) (v : Fin p → ℝ)
    (hv : P.expect (fun a => spin (V a)) ∈ Set.Ioo (-1) 1) :
    P.logMean 1 (fun a => lastCost θ j (V a) v) =
      FiniteLaw.spinLog θ (join j (Real.artanh (P.expect (fun a => spin (V a)))) v) := by
  let x := Real.artanh (P.expect (fun a => spin (V a)))
  let h := fun s => Real.exp (lastCost θ j s v)
  change Real.log (P.expect (fun a => Real.exp (1*lastCost θ j (V a) v)))/1=_
  simp only [one_mul,div_one]
  rw [← FiniteLaw.expect_map P V h]
  let e := Fin.insertNthEquiv (fun _ : Fin (p+1) => Spin) j
  unfold FiniteLaw.spinLog
  congr 1
  refine Eq.trans ?_ (Eq.trans (e.sum_comp (fun s => (∏ i, q (join j x v i) (s i))*Real.exp (θ s))) ?_)
  case refine_2 => congr!
  rw [Fintype.sum_prod_type]
  unfold FiniteLaw.expect
  apply Finset.sum_congr rfl
  intro s _
  rw [FiniteLaw.map_spin_weight P V hv]
  dsimp only [h]
  rw [last_exp]
  unfold FiniteLaw.expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change q x s * ((∏ i, q (v i) (t i)) * Real.exp (θ (join j s t))) =
    (∏ i, q (join j x v i) (join j s t i))*Real.exp (θ (join j s t))
  rw [Fin.prod_univ_succAbove _ j, mul_assoc]
  simp

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
