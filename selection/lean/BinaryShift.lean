module
public import BinaryMeans

@[expose] public section
open Selection Real Finset MeasureTheory
noncomputable section
namespace Sparse.Binary

def g (c δ z : ℝ) := (c+δ*z)*(log (c+δ*z)-1)
def pairTerm (c δ : ℝ) (ν : Eval ℝ) := ν fun y => ν fun z => g c δ (y*z)
def unscaled (m : ℝ) (v : Bool → ℝ) := total v * log (exp (-m) * total v)
def psi (p : Law) (c δ : ℝ) (η : Eval ℝ) :=
  cloud p (push η (mark c δ)) (unscaled (mass η))
def potential (p : Law) (c δ u : ℝ) (ξ ν : Eval ℝ) :=
  psi p c δ (ξ + u • ν) - u/2 * pairTerm c δ ν

theorem affine (c δ : ℝ) (μ : Trial Bool) :
    energy (link c δ) μ = 1 + pairTerm c δ (image μ) := by
  have he (v : Fin 2 → Law) :
      phi (multi (link c δ) v) = 1 + g c δ (mean (v 0)*mean (v 1)) := by
    rw [pair,mul_assoc]
    unfold phi g
    ring
  simp only [energy,batch,he,Fin.cons_zero,pairTerm,image,push,av]
  have hc : Continuous mean := (Selection.Dist.continuous_apply true).sub
    (Selection.Dist.continuous_apply false)
  have hg : Continuous (g c δ) := by
    have hh : g c δ = fun z => phi (c+δ*z)-1 := by ext;unfold g phi;ring
    rw [hh]
    exact (phi_ct.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      continuous_const
  have h1 (p : Law) : Continuous (fun q => g c δ (mean p * mean q)) :=
    hg.comp (continuous_const.mul hc)
  have h2 : Continuous (fun p => av μ fun q => g c δ (mean p * mean q)) :=
    av_vary continuous_const (hg.comp ((hc.comp continuous_fst).mul (hc.comp continuous_snd)))
  change av μ (fun p => av μ (fun q => 1 + g c δ (mean p * mean q))) =
    1 + av μ (fun p => av μ (fun q => g c δ (mean p * mean q)))
  simp_rw [fun p => av_add μ (continuous_const (y:=(1:ℝ))) (h1 p),av_const]
  rw [av_add μ continuous_const h2,av_const]

theorem unscaled_eq (m : ℝ) :
    unscaled m = fun v => score v - m * total v := by
  ext v
  unfold unscaled score
  by_cases h : total v = 0
  · simp [h]
  rw [log_mul (exp_pos _).ne' h,log_exp]
  ring

theorem site_shift {c δ b : ℝ} (p : Law) (η : Eval ℝ) (h : Valid (push η (mark c δ)) b) :
    cost p (push η (mark c δ)) = psi p c δ η + mass η := by
  rw [cost,psi,unscaled_eq,cloud_eq,cloud_eq,h.observe_sub growth_score
    (growth_total.left _),h.observe_left growth_total.ct,h.observe_total,total_dist]
  ring

theorem normalization {c δ u b : ℝ} (p : Law) (μ : Trial Bool) (ξ : Eval ℝ)
    (hx : Valid (push ξ (mark c δ)) b)
    (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (hu : 0 ≤ u) :
    value p (link c δ) (u/2) (push ξ (mark c δ)) μ =
      potential p c δ u ξ (image μ) + mass ξ + u/2 := by
  have hl := hx.plus (messages_valid hx.ge hw (show 0 ≤ u / 2 by positivity) μ)
  rw [incoming] at hl
  have hm : mass (image μ) = 1 := av_const μ 1
  rw [value,incoming,site_shift _ _ hl,mass_add,mass_smul,hm,affine,potential]
  norm_num
  ring

theorem exponent (ξ : Eval ℝ) (r : Regular ξ) (c δ : ℝ) (i : Bool) :
    push ξ (mark c δ) (fun w => 1 - w i) =
      (1-c) * mass ξ - δ * spin i * ξ id := by
  have he : (fun z => 1 - mark c δ z i) =
      (fun z => (1-c)*(1:ℝ) - δ * spin i * id z) := by ext;unfold mark;simp;ring
  unfold push
  rw [he,r.sub (f:=fun _ => (1-c)*1) (g:=fun z => δ*spin i * id z) continuous_const (continuous_const.mul continuous_id),r.left _ continuous_const,
    r.left _ continuous_id]
  rfl
end Sparse.Binary
