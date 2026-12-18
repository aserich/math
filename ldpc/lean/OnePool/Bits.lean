module
public import OnePool.Average
public import Sockets.TypedBoundary

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]

abbrev Bias := Selection.Dist Bool
abbrev Belief := Trial Bool

def fair : Bias := Selection.Dist.uniform Bool

theorem fair_E (f : Bool → ℝ) : fair.E f = (f true + f false)/2 := by
  simp [fair,Selection.Dist.uniform_E]

def bit (x : Bool) : ℝ := if x then -1 else 1

@[simp] theorem abs_bit (x : Bool) : |bit x| = 1 := by cases x <;> norm_num [bit]

def mag (p : Bias) := p.E bit

theorem mag_ct : Continuous mag :=
  Selection.Dist.continuous_E (p := id) (f := fun _ => bit)
    continuous_id (fun _ => continuous_const)

theorem mag_bound (p : Bias) : |mag p| ≤ 1 :=
  abs_le.mpr (p.bounds (f := bit) fun i => abs_le.mp (abs_bit i).le)

def wordSign (I : Finset (Fin k)) (x : Fin k → Bool) := ∏ i ∈ I, bit (x i)

theorem abs_sign (I : Finset (Fin k)) (x : Fin k → Bool) : |wordSign I x| = 1 := by
  simp [wordSign,abs_prod]

theorem restricted_product {X : Type} (I : Finset (Fin k)) (f : X → ℝ) (x : Fin k → X) :
    (∏ i ∈ I, f (x i)) = ∏ i, if i ∈ I then f (x i) else 1 := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]

def prediction (I : Finset (Fin k)) (p : Fin k → Bias) := ∏ i ∈ I, mag (p i)

theorem predict (I : Finset (Fin k)) (p : Fin k → Bias) :
    (joint p).E (wordSign I) = prediction I p := by
  let f := fun i x => if i ∈ I then bit x else 1
  have he : wordSign I = fun x => ∏ i, f i (x i) := funext (restricted_product I bit)
  rw [he,joint_E_prod p f,prediction,restricted_product I mag]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h,f,mag,Selection.Dist.const]

theorem prediction_ct (I : Finset (Fin k)) : Continuous (prediction I) :=
  continuous_finsetProd I (f := fun i (u : Fin k → Bias) => mag (u i)) fun i _ => mag_ct.comp (continuous_apply i)

theorem prediction_bound (I : Finset (Fin k)) (p : Fin k → Bias) : |prediction I p| ≤ 1 := by
  rw [prediction,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => mag_bound _

def moment (μ : Belief) (n : ℕ) := av μ (fun p => mon n (mag p))

theorem moment_nn (μ : Belief) (n : ℕ) : 0 ≤ moment μ n :=
  (av_mean μ).pos (mag_ct.pow _) fun _ _ => mon_nn n _


end
end OnePool
