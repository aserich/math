module
public import Bethe.Potts
public import Bethe.Response
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section
namespace Bethe.Ising
noncomputable section
open Finset Real Channel
open scoped Classical

variable {w v u : ℝ}

def J (w : ℝ) := log (1+w)/2
def sign : Bool → ℝ | false => -1 | true => 1

def sumSpins (G : Graph) (h : G.V → ℝ) (j : G.E → ℝ) :=
  ∑ σ : G.V → Bool, exp ((∑ e, j e * sign (σ (G.left e)) * sign (σ (G.right e))) +
    ∑ i, h i * sign (σ i))

theorem interaction (hw : 0 ≤ w) (a b : Bool) :
    (1 + if a = b then w else 0) = exp (J w + J w * sign a * sign b) := by
  have he : J w + J w = log (1+w) := by unfold J;ring
  cases a <;> cases b <;> simp [sign,he,exp_log (by positivity : 0 < 1+w)]

theorem field (b : ℝ) (a : Bool) :
    (if a = true then b else 0) = b/2 + b/2 * sign a := by
  cases a <;> simp [sign]

/-- Exact conversion, with both constants and the spin sum explicit. -/
theorem partition (G : Graph) (b : G.V → ℝ) (w : G.E → ℝ) (hw : 0 ≤ w) :
    G.Z 1 b w =
      exp ((∑ e, J (w e)) + ∑ i, b i / 2) *
      sumSpins G (fun i => b i / 2) (fun e => J (w e)) := by
  have hp := G.marked_potts true b w
  norm_num at hp
  rw [← hp,Graph.potts,sumSpins,mul_sum]
  apply sum_congr rfl
  intro σ _
  have hi (e : G.E) := interaction (show 0 ≤ w e from hw e) (σ (G.left e)) (σ (G.right e))
  have he := prod_congr (rfl : (univ : Finset G.E) = univ) (fun e _ => hi e)
  have hv := sum_congr (rfl : (univ : Finset G.V) = univ) (fun i _ => field (b i) (σ i))
  erw [he,hv]
  rw [← Real.exp_sum,← exp_add,← exp_add,sum_add_distrib,sum_add_distrib]
  congr 1;ring

def magnet (u : ℝ) := tanh (u/2)
def tau (w : ℝ) := tanh (J w)

theorem half (u : ℝ) : magnet u = (exp u - 1)/(exp u + 1) := by
  rw [magnet,tanh_eq]
  have h := Real.exp_pos (u/2)
  rw [← mul_div_mul_right _ _ h.ne',add_mul,sub_mul,
    ← Real.exp_add,← Real.exp_add,neg_add_cancel,Real.exp_zero,add_halves]

theorem magnet_spin (u : ℝ) : magnet u = 2*spin 1 u - 1 := by
  rw [half,spin];field_simp;ring

theorem magnet_mono : StrictMono magnet := by
  intro u v huv
  rw [magnet_spin,magnet_spin]
  linarith only [spin_strict (by norm_num : (0:ℝ) < 1) huv]

theorem magnet_nn (hu : 0 ≤ u) : 0 ≤ magnet u := by
  simpa [magnet] using magnet_mono.monotone hu

theorem tau_eq (hw : 0 ≤ w) : tau w = w/(2+w) := by
  change magnet (log (1+w)) = _
  rw [half,exp_log (by positivity)]
  ring_nf

theorem transformed (hw : 0 ≤ w) (u : ℝ) : magnet (g 1 w u) = tau w * magnet u := by
  rw [half,tau_eq hw,half,g,exp_log (by positivity)]
  field_simp
  ring

theorem response (hw : 0 ≤ w) (u : ℝ) :
    artanh (tau w * magnet u) = g 1 w u / 2 := by rw [← transformed hw,magnet,artanh_tanh]

end
end Bethe.Ising
