module
public import Extremes.Entropy

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {W : (Fin k → Bool) → ℝ}

def reward (W : (Fin k → Bool) → ℝ) (t : ℝ) (μ : Trial Bool) :=
  av (response prior W t 0 μ) entropy - t * batch (av μ) k (dependence W)

theorem reward_eq (hw : 0 ≤ W) (ht : 0 ≤ t) (e : Bary prior μ) :
    reward W t μ = entropy prior - t * truth prior W + value prior W t 0 μ := by
  obtain ⟨_,hb,h⟩ := finite_cap W hw
  have hh := (messages_valid hb h ht μ).cloud_entropy prior
  have hd := tensor_dependence (μ:=fun _ => μ) (u:=fun _ => prior) (fun _ => e) hw
  simp only [tensor_same] at hd
  let G := fun x j => batch (av μ) k fun q => phi (slice W q j x)
  have hc : known prior (messages t W μ) = t * ∑ j : Fin k, prior.E (fun x => G x j) := by
    change prior.E (fun x => t * ∑ j, G x j) = _
    rw [prior.left,prior.sum univ G]
  change batch (av μ) k (dependence W) = truth prior W + ((k:ℝ)-1) * energy W μ -
    ∑ j, prior.E (fun x => G x j) at hd
  rw [reward,response,zero_add,hh,hc,hd,value_zero,bethe]
  change _ = _ + (cost prior (messages t W μ) - _)
  ring

theorem reward_fixed (hf : response prior W t 0 μ = μ) :
    reward W t μ = entropyValue W t μ := by rw [reward,hf,entropyValue]

theorem reward_comparison (hw : 0 ≤ W) (ht : 0 ≤ t) (hm : Bary prior μ)
    (h : Below (response prior W t 0 μ) μ) :
    ∃ ν, response prior W t 0 ν = ν ∧ reward W t μ ≤ entropyValue W t ν := by
  obtain ⟨_,hb,hb'⟩ := finite_cap W hw
  obtain ⟨ν,hf,hg⟩ := comparable_fixed (Valid.zero hb) hb' ht (p:=prior) (Or.inr h)
  refine ⟨ν,hf,?_⟩
  have hn := ((fixed_iff hb' hb ht).mpr hf).1
  rw [← reward_fixed hf,reward_eq hw ht hm,reward_eq hw ht hn]
  exact add_le_add_right hg _

theorem ceiling (hw : 0 ≤ W) (ht : 0 ≤ t) (μ : Trial Bool) :
    entropyValue W t μ ≤ 3/4 * av μ spread := by
  have h : 0 ≤ batch (av μ) k (dependence W) :=
    ((av_mean μ).iid k).pos (dependence_ct hw) (fun u _ => dependence_nn hw u)
  have hh : Continuous (fun p => 3/4 * spread p) := continuous_const.mul spread_ct
  rw [entropyValue,← av_left]
  exact (sub_le_self _ (mul_nonneg ht h)).trans (av_mono μ entropy_ct hh entropy_ceiling)

end
end Selection.Extremes
