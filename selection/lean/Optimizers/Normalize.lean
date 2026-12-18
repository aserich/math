module
public import Optimizers.Equality

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem phi_rescale {c : ℝ} (hc : 0 < c) (x : ℝ) :
    phi (c*x) = c*phi x + (c*log c)*x + (1-c) := by
  by_cases hx : x = 0
  · simp [hx,phi]
  unfold phi
  rw [log_mul hc.ne' hx]
  ring

theorem probe_rescale (hm : Bary p μ) {c : ℝ} (hc : 0 < c) (v : Q → ℝ) :
    probe μ (c • v) = c*probe μ v + (c*log c)*p.E v + (1-c) := by
  have he : ridge (c • v) = fun q : Dist Q => c * ridge v q + (c*log c)*q.E v + (1-c) := by
    funext q
    have hh : q.E (c • v) = c*q.E v := by
      unfold Dist.E
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [ridge,hh,phi_rescale hc]
    rfl
  unfold probe
  have ha : Continuous fun q => c * ridge v q := continuous_const (y:=c) |>.mul (ridge_p v)
  have hb : Continuous fun q : Dist Q => (c*log c)*q.E v := continuous_const (y:=c*log c) |>.mul (E_p_ct v)
  have hd : Continuous fun q : Dist Q => c * ridge v q + (c*log c)*q.E v := ha.add hb
  rw [he,av_add μ hd (continuous_const (y:=1-c)),av_add μ ha hb,av_left,av_left,hm.linear,av_const]

variable [Nonempty Q] {θ : ℝ}

def factorOf (v : Q → ℝ) := (Dist.uniform Q).E v

theorem factor_one : factorOf (1:Q → ℝ) = 1 := (Dist.uniform Q).const 1

theorem factor_total (v : Q → ℝ) :
    (Fintype.card Q:ℝ) * factorOf v = ∑ i, v i := by
  unfold factorOf Dist.E
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (Fintype.card Q:ℝ) * ((Fintype.card Q:ℝ)⁻¹*v i) = v i
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def preimage (θ : ℝ) (v : Q → ℝ) (i : Q) := 1 + (v i / factorOf v - 1) / θ

theorem preimage_sum (θ : ℝ) (hc : 0 < factorOf v) :
    ∑ i, preimage θ v i = (Fintype.card Q:ℝ) := by
  simp only [preimage,sum_add_distrib,sum_sub_distrib,← Finset.sum_div,sum_const,
    card_univ,nsmul_eq_mul,mul_one,← factor_total v,mul_div_cancel_right₀ _ hc.ne',
    sub_self,zero_div,add_zero]

end
end Selection.Optimizers
