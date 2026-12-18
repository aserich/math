module
public import Extremes.Incident

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))} {j : Fin k}
  {F : (Bool → ℝ) → ℝ}

theorem coordinate (c : Bool) : Gauge (fun v => v c) := ⟨continuous_apply c,fun _ _ _ => rfl⟩

theorem min_gauge : Gauge minimum := by
  refine ⟨minimum_ct,fun a ha v => ?_⟩
  exact (min_mul_of_nonneg _ _ ha).symm

theorem geo_gauge : Gauge geometric := by
  refine ⟨geometric_ct,fun a ha v => ?_⟩
  unfold geometric
  rw [mul_mul_mul_comm,Real.sqrt_mul' _ (mul_nonneg ha ha),Real.sqrt_mul_self ha]

def bearing (B : Finset (Finset (Fin k))) (a : ℝ) (j : Fin k) :=
  ∑ S ∈ B, if j ∈ S then a ^ (S.card-1) else 0

theorem at_bearing (d : System B) (hS : S ∈ B) (hj : j ∈ S) (a : ℝ) :
    bearing B a j = a ^ (S.card-1) := by
  unfold bearing
  rw [sum_eq_single_of_mem S hS,ite_eq_left hj]
  intro T ht hn
  exact ite_eq_right (disjoint_left.mp (d.disjoint S hS T ht hn.symm) hj)

theorem sum_bearing (B : Finset (Finset (Fin k))) (a : ℝ) :
    ∑ j, bearing B a j = influence B a := by
  unfold bearing influence
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,show univ.filter (fun j => j ∈ S) = S by ext i; simp,sum_const,nsmul_eq_mul]

theorem unskewed (d : System B) (cov : Covers B) (h : θ ∈ Set.Ico (0:ℝ) 1)
    (e : Bary prior μ) (j : Fin k) (c : Bool) :
    slot (interactionRate θ B) μ j (fun v => v c) = 1 := by
  obtain ⟨S,hs,hj⟩ := cov j
  rw [slot_eval d hs hj h (coordinate c) e,← tensor_same]
  have hn : (S.erase j).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hj]; have := d.wide S hs; omega)
  let A := fun _ : Fin k => mag
  have hc : ∀ i, Continuous (A i) := fun _ => mag_ct
  have m := tensor_mean (D:=fun _ : Fin k => av μ) (fun _ => av_mean μ)
  have he := mean_signed (D:=fun _ => av μ) (fun _ => av_mean μ) hc (fun _ => mag_bary e) hn
  have ca := many_ct hc (S.erase j)
  unfold oneMessage
  erw [m.add continuous_const (continuous_const.mul (continuous_const.mul ca)),m.const,
    m.left θ (continuous_const.mul ca),m.left (spin c) ca,he]
  ring

theorem drift_one (d : System B) (cov : Covers B) (h : θ ∈ Set.Ico (0:ℝ) 1)
    (e : Bary prior μ) (t : ℝ) :
    drift (messages t (interactionRate θ B) μ) = 1 := by
  funext c
  rw [(messages_reg t _ μ).drift_eq,messages_mass]
  change exp (_ - t * ∑ j, slot _ μ j (fun v => v c)) = 1
  simp only [unskewed d cov h e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sub_self,exp_zero]

end
end Selection.Extremes
