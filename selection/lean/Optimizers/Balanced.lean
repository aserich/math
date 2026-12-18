module
public import Optimizers.Colors

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [DecidableEq Q] [Nonempty Q] {θ : ℝ}

theorem slice_fair (j : Fin k) (c : Q) :
    slice (table Q k θ) (fun _ => Dist.uniform Q) j c = 1 := by
  rw [single,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have h : Dist.uniform Q c = (Fintype.card Q:ℝ)⁻¹ := rfl
  rw [h,inv_pow,mul_inv_cancel₀ (by positivity)]
  ring

theorem neutral (hm : Bary (Dist.uniform Q) μ) (k : ℕ) (θ t : ℝ) :
    drift (messages t (table Q k θ) μ) = 1 := by
  funext c
  have hh (j : Fin k) : batch (av μ) k (fun x => slice (table Q k θ) x j c) = 1 := by
    have hg := bary_truth (μ:=fun _ => μ) (u:=fun _ => Dist.uniform Q)
      (fun _ => hm) (held (table Q k θ) j c)
    rw [tensor_same] at hg
    simp only [slice_as_mean]
    exact hg.trans ((slice_as_mean _ _ _ _).symm.trans (slice_fair j c))
  have hz (j : Fin k) : batch (av μ) k (fun x => 1-slice (table Q k θ) x j c) = 0 := by
    have ha := (av_mean μ).iid k
    have hc : Continuous fun x => slice (table Q k θ) x j c := (continuous_apply c).comp (slice_u _ j)
    rw [ha.sub continuous_const hc,ha.const,hh]
    ring
  simp only [drift,messages,hz,sum_const_zero,mul_zero,exp_zero,Pi.one_apply]

def direction (p : Dist Q) (c : Q) := (Fintype.card Q:ℝ)*p c - 1
def message (θ : ℝ) (p : Dist Q) (c : Q) := 1 + θ*direction p c

theorem companion (j i : Fin k) (hi : i ≠ j) (p : Dist Q) :
    slice (table Q k θ) (Function.update (fun _ => Dist.uniform Q) i p) j = message θ p := by
  ext c
  have hm := mem_erase.mpr ⟨hi,mem_univ i⟩
  have hh : 2 ≤ k := by
    have hn := card_le_univ ({i,j} : Finset (Fin k))
    simpa [hi] using hn
  have he : (∏ x ∈ (univ.erase j).erase i,
      (Function.update (fun _ => Dist.uniform Q) i p x) c) = ((Fintype.card Q:ℝ)⁻¹)^(k-2) := by
    rw [prod_congr (s₂:=(univ.erase j).erase i) (g:=fun _ => (Fintype.card Q:ℝ)⁻¹) rfl
      (fun x hx => by rw [Function.update_of_ne (mem_erase.mp hx).1]; rfl),prod_const,
      card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [show k-1-1 = k-2 by omega]
  rw [single,← mul_prod_erase _ _ hm,he,Function.update_self]
  rw [show k-1 = k-2+1 by omega,pow_succ,inv_pow,message,direction]
  field_simp

end
end Selection.Optimizers
