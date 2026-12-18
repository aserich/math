module
public import Cycles.Projection

@[expose] public section
namespace Cycles.Frame
noncomputable section
open Finset Real
open scoped Classical

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
variable (F : Frame I) (p : Dist U) (l : ℕ)

def total (p : Dist U) (f : Field I U ℝ) :=
  (Dist.uniform (Priority I)).E (fun r => (p.iid I).E fun u => ∑ i, f (r,i) u)

theorem total_sum (f : Field I U ℝ) :
    total p f = (∑ a, (p.iid I).E (f a)) / Fintype.card (Priority I) := by
  rw [total,Dist.uniform_E,Fintype.sum_prod_type]
  simp only [Dist.sum]

theorem total_const (a : ℝ) :
    total p (I := I) (fun _ _ => a) = (Fintype.card I : ℝ) * a := by simp [total]

theorem total_mono {f g : Field I U ℝ} (h : ∀ a u, f a u ≤ g a u) : total p f ≤ total p g :=
  Dist.mono _ fun _ => Dist.mono _ fun _ => sum_le_sum (fun _ _ => h _ _)

theorem total_add (f g : Field I U ℝ) :
    total p (fun a u => f a u + g a u) = total p f + total p g := by
  simp only [total,sum_add_distrib,Dist.add]

theorem total_sub (f g : Field I U ℝ) :
    total p (fun a u => f a u - g a u) = total p f - total p g := by
  simp only [total,sum_sub_distrib,Dist.sub]

theorem total_smul (f : Field I U ℝ) (c : ℝ) :
    total p (fun a u => c * f a u) = c * total p f := by
  simp only [total,← mul_sum,Dist.left]

theorem total_sums {X : Type} [Fintype X] (f : X → Field I U ℝ) :
    total p (fun a u => ∑ x, f x a u) = ∑ x, total p (f x) := by
  simp only [total_sum,Dist.sum,← Finset.sum_div]
  rw [sum_comm]

def pred (f : Field I U ℝ) : Field I U ℝ := fun a u => F.project p l a f u

theorem tower (f : Field I U ℝ) : total p (F.pred p l f) = total p f := by
  rw [total_sum,total_sum]
  exact congrArg (· / (Fintype.card (Priority I) : ℝ)) (F.integral p l f)

theorem test (f t : Field I U ℝ) (ht : F.Local l t) :
    total p (fun a u => F.pred p l f a u * t a u) =
    total p (fun a u => f a u * t a u) := by
  rw [total_sum,total_sum]
  exact congrArg (· / (Fintype.card (Priority I) : ℝ)) (F.orthogonal p l f t ht)

def variance (f : Field I U ℝ) := total p (fun a u => (F.pred p l f a u)^2)

variable {l} {m : ℕ}

theorem variance_nn (l : ℕ) (f : Field I U ℝ) : 0 ≤ F.variance p l f := by
  simpa only [total_const,mul_zero,variance] using
    total_mono p (f := fun _ _ => 0) (g := fun a u => (F.pred p l f a u)^2)
      (fun _ _ => sq_nonneg _)

theorem variance_le (l : ℕ) (f : Field I U ℝ) (hf : ∀ a u, f a u ∈ Set.Icc (0:ℝ) 1) :
    F.variance p l f ≤ Fintype.card I := by
  unfold variance
  refine (total_mono p (g := fun _ _ => 1) ?_).trans_eq (by rw [total_const,mul_one])
  intro a u
  have h : F.pred p l f a u ∈ Set.Icc (0:ℝ) 1 :=
    (F.prob p l a).bounds (fun x => hf _ _)
  exact pow_le_one₀ h.1 h.2

theorem increments (f : Field I U ℝ) (h : l ≤ m) :
    total p (fun a u => (F.pred p m f a u - F.pred p l f a u)^2) =
      F.variance p m f - F.variance p l f := by
  let v := F.pred p l f
  let w := F.pred p m f
  have hv : F.Local l v := F.project_local p l f
  have he : total p (fun a u => w a u * v a u) = total p (fun a u => (v a u)^2) := by
    simp only [w,pow_two,F.test p m f v (hv.mono h)]
    exact (F.test p l f v hv).symm
  have hh (a : Anchor I) (u : I → U) :
      (w a u - v a u)^2 = (w a u)^2 - 2 * (w a u * v a u) + (v a u)^2 := by ring
  change total p (fun a u => (w a u - v a u)^2) = _
  simp_rw [hh]
  rw [total_add,total_sub,total_smul,he]
  change _ = total p (fun a u => (w a u)^2) - total p (fun a u => (v a u)^2)
  ring

/-- The loss of a bounded test across nested predictions, paid from the sum
of squares of the martingale increments. -/
theorem loss (f t : Field I U ℝ) (h : l ≤ m) (ht : F.Local m t)
    {D c : ℝ} (hd : ∀ a u, |t a u| ≤ D) (hc : 0 < c) :
    total p (fun a u => f a u * t a u) - total p (fun a u => F.pred p l f a u * t a u) ≤
    c * (F.variance p m f - F.variance p l f) + (Fintype.card I : ℝ) * (D^2 / c) := by
  rw [← F.test p m f t ht,← F.increments p f h,← total_smul,
    ← total_const p (I := I) (D^2 / c),← total_add,← total_sub]
  apply total_mono
  intro a u
  rw [← sub_mul]
  let d := F.pred p m f a u - F.pred p l f a u
  change d * t a u ≤ c * d^2 + D^2/c
  rw [← sub_le_iff_le_add',le_div_iff₀ hc]
  have hq : (t a u)^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hd a u) 2
  nlinarith only [hq,sq_nonneg (c*d - t a u),sq_nonneg (c*d + t a u),sq_nonneg D,
    sq_nonneg (2*c*d - t a u)]

end
end Cycles.Frame
