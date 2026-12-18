module
public import OnePool.Info

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]

variable {X : Type}

theorem gain_report [Fintype X] (f : X → ℝ) (ν : Selection.Dist T) (z : T → ℝ)
    (p : Selection.Dist X) :
    gain (report f ν z) p = ν.E fun t => divFair (z t * p.E f) := by
  unfold gain report draw ridge
  rw [Selection.Dist.prod_E]
  refine ν.eq fun t => ?_
  rw [fair_E,divFair]
  have hu (b : Bool) : p.E (likelihood f z (t,b)) = 1 + bit b * z t * p.E f := by
    exact (p.add (fun _ => 1) (fun x => bit b * z t * f x)).trans
      (congrArg₂ (· + ·) (p.const 1) (p.left f _))
  dsimp only
  rw [hu,hu]
  simp [bit,sub_eq_add_neg,add_comm]

theorem divFair_ct : Continuous divFair :=
  ((phi_ct.comp (continuous_const.add continuous_id)).add
    (phi_ct.comp (continuous_const.sub continuous_id))).div_const 2

theorem finite_exchange [TopologicalSpace X] {E : Eval X} (r : Mean E)
    (ν : Selection.Dist T) (f : X → T → ℝ) (hc : ∀ t, Continuous fun x => f x t) :
    E (fun x => ν.E (f x)) = ν.E fun t => E fun x => f x t := by
  unfold Selection.Dist.E
  rw [r.sum _ (f := fun t x => ν t * f x t) (fun t _ => continuous_const.mul (hc t))]
  exact sum_congr rfl fun t _ => r.left _ (hc t)

theorem check_info (I : Finset (Fin k)) (ν : Selection.Dist T) (z : T → ℝ)
    (μ : Fin k → Belief) :
    H (report (wordSign I) ν z) μ = ν.E fun t => info I (z t) μ := by
  have he : edge (report (wordSign I) ν z) =
      fun p => ν.E fun t => divFair (z t * prediction I p) := by
    funext p
    rw [edge,gain_report,predict]
  rw [H,he]
  exact finite_exchange (inputs_mean μ) ν (fun p t => divFair (z t * prediction I p))
    fun _ => divFair_ct.comp (continuous_const.mul (prediction_ct I))

theorem check_tangent (I : Finset (Fin k)) (ν : Selection.Dist T) {z : T → ℝ}
    (hz : ∀ t, |z t| ≤ 1) (x y : Belief) :
    (∑ j, H (report (wordSign I) ν z) (Function.update (fun _ => x) j y)) ≤
      H (report (wordSign I) ν z) (fun _ => y) +
      ((k:ℝ)-1)*H (report (wordSign I) ν z) (fun _ => x) := by
  simp only [check_info]
  rw [← ν.sum univ (fun t j => info I (z t) (Function.update (fun _ => x) j y)),
    ← ν.left,← ν.add]
  exact ν.mono fun t => info_tangent I x y (hz t)


end
end OnePool
