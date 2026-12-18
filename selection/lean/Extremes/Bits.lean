module
public import Extremes.Groups

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


def prior : Dist Bool := Dist.uniform Bool
def spin (i : Bool) : ℝ := if i then 1 else -1
def mag (p : Dist Bool) := p true - p false

theorem fair (i : Bool) : prior i = 1/2 := by
  change (Fintype.card Bool : ℝ)⁻¹ = _
  simp

theorem fair_avg (v : Bool → ℝ) : prior.E v = (v true + v false)/2 := by
  rw [prior,Dist.uniform_E,Fintype.sum_bool]
  norm_num

theorem split_mass (p : Dist Bool) : p true + p false = 1 := by
  have h : ∑ i, p i = 1 := p.2.2
  rwa [Fintype.sum_bool] at h

theorem mag_ct : Continuous mag :=
  (Dist.continuous_apply true).sub (Dist.continuous_apply false)

theorem mag_mean (p : Dist Bool) : p.E spin = mag p := by
  simp [Dist.E,mag,spin,sub_eq_add_neg]

theorem mag_atom (x : Bool) : mag (atom x) = spin x := by
  cases x <;> norm_num [mag,spin,atom_apply]

theorem mag_prior : mag prior = 0 := by rw [mag,fair,fair,sub_self]

theorem mag_bary (h : Bary prior μ) : av μ mag = 0 := by
  unfold mag
  rw [av_sub μ (Dist.continuous_apply _) (Dist.continuous_apply _),h,h,fair,fair,sub_self]

theorem mag_abs (p : Dist Bool) : |mag p| ≤ 1 := by
  unfold mag
  rw [abs_le]
  constructor <;> linarith [split_mass p,p.nn true,p.nn false]

theorem spin_abs (i : Bool) : |spin i| = 1 := by cases i <;> simp [spin]

theorem tensor_bits (u : Fin k → Dist Bool) (f : (Fin k → Bool) → ℝ) :
    tensor (fun i => (u i).E) f = multi f u := by
  classical
  have hm := fun i => (u i).E_mean
  have h := tensor_mean (D := fun i => (u i).E) hm
  let v (z : Fin k → Bool) (i : Fin k) (s : Bool) : ℝ := if s=z i then 1 else 0
  have m (z : Fin k → Bool) (i : Fin k) : (u i).E (v z i) = u i (z i) := by
    simp [v,Dist.E]
  have c (z : Fin k → Bool) (i : Fin k) : Continuous (v z i) := continuous_of_discreteTopology
  let G (z w : Fin k → Bool) := (∏ i, v z i (w i)) * f z
  have hg (w : Fin k → Bool) : ∑ z, G z w = f w := by
    simp [G,v,Fintype.prod_ite_zero,← funext_iff]
  calc
    _ = _ := congrArg (tensor (fun i => (u i).E)) (funext hg).symm
    _ = _ := h.sum univ (f := G) (fun _ _ => continuous_of_discreteTopology)
    _ = _ := by
      unfold multi
      refine sum_congr rfl fun z _ => ?_
      unfold G
      rw [h.right _ (many_ct (c z) univ),many_eval hm (c z)]
      simp only [m]

end
end Selection.Extremes
