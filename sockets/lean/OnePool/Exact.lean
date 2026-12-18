module
public import OnePool.Grouped

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

/-- Noiseless parity, including the empty parity. -/
def hard (I : Finset (Fin k)) := report (wordSign I) (Selection.Dist.uniform Unit) (fun _ => 1)

theorem hard_apply (I : Finset (Fin k)) (f : (Config Bool k → ℝ) → ℝ) :
    hard I f = fair.E fun y => f fun x => 1 + bit y * wordSign I x := by
  simp only [hard,report,draw,Selection.Dist.prod_E,show ∀ y, likelihood (wordSign I) (fun _ : Unit => 1) y =
    fun x => 1 + bit y.2 * wordSign I x from fun y => funext fun _ => by simp [likelihood],Selection.Dist.const]

theorem hard_block (I : Finset (Fin k)) : Block (hard I) 2 :=
  channel (abs_sign I) _ (by simp)

theorem hard_tangent (l : P.Good b) (hp : ∀ i, P.fac i = hard (atCheck P.check i)) :
    Tangent P.model.factor P.tag :=
  grouped (q := fun _ => Selection.Dist.uniform Unit) (z := fun _ _ => 1)
    l (by simp) hp

theorem hard_info (I : Finset (Fin k)) (μ : Fin k → Belief) :
    H (hard I) μ = info I 1 μ := by rw [hard,check_info,Selection.Dist.const]

theorem divFair_neg (x : ℝ) : divFair (-x) = divFair x := by
  simp [divFair,sub_eq_add_neg,add_comm]

theorem divFair_one : divFair 1 = log 2 := by norm_num [divFair,phi];ring

theorem sign_cost (v : ℝ) (hv : |v| = 1) :
    fair.E (fun y => phi (1 + bit y * v)) = log 2 := by
  have he : fair.E (fun y => phi (1 + bit y * v)) = divFair v := by
    simp [fair_E,bit,divFair,sub_eq_add_neg,add_comm]
  rw [he]
  rcases abs_cases v with h|h
  · rw [← h.1,hv,divFair_one]
  rw [show v = -1 by linarith [h.1],divFair_neg,divFair_one]

theorem hard_known (I : Finset (Fin k)) (p : Selection.Dist (Config Bool k)) :
    known p (hard I) = log 2 := by
  rw [known,← p.const (log 2)]
  refine p.eq fun x => ?_
  rw [hard_apply]
  exact sign_cost _ (abs_sign I x)

theorem predict_given {j : Fin k} (hj : j ∈ I) (p : Fin k → Bias) (c : Bool) :
    prediction I (Function.update p j (atom c)) = bit c * prediction (I.erase j) p := by
  rw [prediction,← mul_prod_erase _ _ hj,Function.update_self]
  have h : mag (atom c) = bit c := Selection.Dist.atom_E _ _
  rw [h,prediction]
  exact congrArg (bit c * ·) (prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (mem_erase.mp hi).1])

theorem sign_slice {j : Fin k} (hj : j ∈ I) (p : Fin k → Bias) (y c : Bool) :
    slice (fun x => 1 + bit y * wordSign I x) p j c =
      1 + bit y * (bit c * prediction (I.erase j) p) := by
  let u := Function.update p j (atom c)
  change (joint u).E (fun x => 1 + bit y * wordSign I x) = _
  rw [Selection.Dist.add,Selection.Dist.const,Selection.Dist.left,predict,predict_given hj]


end
end OnePool
