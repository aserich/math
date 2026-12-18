module
public import Selection.Checks

@[expose] public section
open Selection Real Finset MeasureTheory
noncomputable section
namespace Sparse.Binary

abbrev Law := Selection.Dist Bool
def mean (p : Law) := p true - p false
def spin (i : Bool) : ℝ := if i then 1 else -1
def link (c δ : ℝ) (z : Fin 2 → Bool) := c + δ * spin (z 0) * spin (z 1)
def mark (c δ z : ℝ) (i : Bool) := c + δ * spin i * z
def image (μ : Trial Bool) : Eval ℝ := push (av μ) mean

theorem one (p : Law) : p true + p false = 1 := by
  simpa [Fintype.sum_bool] using p.one

theorem range_mean (p : Law) : |mean p| ≤ 1 := by
  unfold mean
  rw [abs_le]
  constructor <;> linarith [p.nn true,p.nn false,one p]

theorem invariant {μ ν : Trial Bool} : image μ = image ν ↔ μ = ν := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  let inv := fun z : ℝ => posterior (atom true) (fun i => (1 + spin i*z)/2)
  have he (p : Law) : inv (mean p) = p := by
    have hh : (fun i => (1 + spin i * mean p)/2) = p.val := by
      funext i
      change _ = p i
      cases i <;> norm_num [spin,mean] <;> linarith [one p]
    unfold inv
    rw [hh]
    have ht : total p.val = 1 := p.one
    rw [posterior,dite_eq_left ⟨by rw [ht];norm_num,p.nn⟩]
    exact Selection.Dist.ext fun i => by simp [ht]
  apply av_ext
  intro f _
  have hx := congrFun h (fun z => f (inv z))
  simpa only [image,push,he] using hx

theorem pair_formula (F : (Fin 2 → Bool) → ℝ) (u : Fin 2 → Law) :
    multi F u = (u 0).E fun x => (u 1).E fun y => F ![x,y] := by
  rw [multi,← (finTwoArrowEquiv Bool).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two,Selection.Dist.E,mul_sum,← mul_assoc]
  rfl

theorem pair (c δ : ℝ) (u : Fin 2 → Law) :
    multi (link c δ) u = c+δ*mean (u 0)*mean (u 1) := by
  rw [pair_formula]
  norm_num [mean,Selection.Dist.E,Fintype.sum_bool,link,spin]
  linear_combination c * ((u 1) true + (u 1) false) * one (u 0) + c * one (u 1)

theorem first (c δ : ℝ) (u : Fin 2 → Law) :
    slice (link c δ) u 0 = mark c δ (mean (u 1)) := by
  funext i
  cases i <;> norm_num [slice,pair,mark,mean,atom_apply,spin]

theorem second (c δ : ℝ) (u : Fin 2 → Law) :
    slice (link c δ) u 1 = mark c δ (mean (u 0)) := by
  funext i
  cases i <;> norm_num [slice,pair,mark,mean,atom_apply,spin]

theorem incoming (c δ u : ℝ) (μ : Trial Bool) (ξ : Eval ℝ) :
    push ξ (mark c δ) + messages (u/2) (link c δ) μ =
      push (ξ + u • image μ) (mark c δ) := by
  ext f
  simp [messages,Fin.sum_univ_two,batch,first,second,Fin.cons_zero,push,image]
  ring

def gamma (p : Law) (c δ u : ℝ) (ξ ν : Eval ℝ) :=
  image (update p (push (ξ + u • ν) (mark c δ)))

theorem fixed_iff (p : Law) (c δ u : ℝ) (ξ : Eval ℝ) (μ : Trial Bool) :
    response p (link c δ) (u/2) (push ξ (mark c δ)) μ = μ ↔
      gamma p c δ u ξ (image μ) = image μ := by
  rw [response,incoming,gamma,invariant]
end Sparse.Binary
