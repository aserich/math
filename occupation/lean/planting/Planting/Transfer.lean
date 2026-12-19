module
public import Planting.Restriction

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

def rescale (X : Batch r s d) (e : Wire X) := Z X e / av (keep X) (Z X)

theorem rescale_eq (X : Batch r s d) (e : Wire X) :
    rescale X e = Y X e / av (keep X) (Y X) := by
  unfold Y
  rw [av_div,div_div_div_cancel_right₀ (firstZ_pos X).ne']
  rfl

theorem retain_close (P : Params r s d) :
    Tendsto (fun X => av (keep X)
      (fun e => |normalized (start d) X e - rescale X e|)) (large r s d) (𝓝 0) := by
  have ha := ((tiltMass_limit P (start d)).inv₀ (exp_pos _).ne').sub
    ((retain_tilt P).inv₀ (exp_pos _).ne')
  have hh := ha.abs.mul (retain_tilt P)
  rw [sub_self,abs_zero,zero_mul] at hh
  refine hh.congr fun X => ?_
  rw [← mul_av]
  refine av_congr fun e _ => ?_
  rw [normalized_eq,rescale_eq,div_eq_inv_mul,div_eq_inv_mul,← sub_mul,
    abs_mul,abs_of_nonneg (Y_nonneg X e)]

theorem bounded_trim (P : Params r s d) (f : ∀ X : Batch r s d, Wire X → ℝ)
    (hf : ∀ X e, |f X e| ≤ 1) {a : ℝ}
    (ht : Tendsto (fun X => av (avoid (start d) X) (f X)) (large r s d) (𝓝 a)) :
    Tendsto (fun X => av (keep X) (f X)) (large r s d) (𝓝 a) := by
  refine trimmed P f (fun _ _ => 1) hf ?_ ht
  simp only [one_mul]
  exact (spacing_limit P 2).congr fun X => av_congr fun e _ => by
    by_cases h : Spaced 2 e <;> simp [h]

theorem retained_law (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∃ z, Tendsto (fun L => finiteLaw d (r+s) (start d) L (fun _ : Fin 0 → ℕ => f)) atTop (𝓝 z) ∧
      Tendsto (fun X => av (keep X) (fun e => f (rescale X e))) (large r s d) (𝓝 z) := by
  obtain ⟨z,hz,hv⟩ := joint_limit P sub (start d) (fun _ : Fin 0 → ℕ => f)
    (fun _ => hf) (fun _ => hl)
  let g := fun X : Batch r s d => fun e => f (normalized (start d) X e)
  have he := bounded_trim P g (fun X e => hf _) hv
  have h1 := he.sub (retain_close P)
  have h2 := he.add (retain_close P)
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have hc (X : Batch r s d) :
      |av (keep X) (g X) - av (keep X) (fun e => f (rescale X e))| ≤
        av (keep X) (fun e => |normalized (start d) X e - rescale X e|) := by
    rw [← av_sub]
    exact (av_abs _ _).trans (av_mono fun e _ => hl _ _)
  refine ⟨z,hz,tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 ?_ ?_⟩
  · intro X
    linarith only [(abs_le.mp (hc X)).2]
  intro X
  linarith only [(abs_le.mp (hc X)).1]

end
end Occupy.Dual
