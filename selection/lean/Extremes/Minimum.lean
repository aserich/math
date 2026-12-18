module
public import Extremes.Balanced

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))} {j : Fin k}
  {F : (Bool → ℝ) → ℝ}

def strength (μ : Trial Bool) := av μ fun p => |mag p|

theorem strength_nn (μ : Trial Bool) : 0 ≤ strength μ :=
  av_support μ mag_ct.abs fun _ _ => abs_nonneg _

theorem single_min (h : 0 ≤ θ) (u : Fin k → Dist Bool) (S : Finset (Fin k)) (j : Fin k) :
    minimum (oneMessage θ S j u) = 1 - θ * ∏ i ∈ S.erase j, |mag (u i)| := by
  unfold minimum oneMessage
  simp only [spin,↓reduceIte,Bool.false_eq_true,one_mul,neg_mul,mul_neg]
  rw [← abs_prod,← show |θ * ∏ i ∈ S.erase j, mag (u i)| = θ * |∏ i ∈ S.erase j, mag (u i)| by rw [abs_mul,abs_of_nonneg h]]
  generalize θ * (∏ i ∈ S.erase j, mag (u i)) = a
  rw [min_def,abs_eq_max_neg,max_def]
  split <;> split <;> linarith

theorem min_slot (d : System B) (cov : Covers B) (h : θ ∈ Set.Ico (0:ℝ) 1)
    (e : Bary prior μ) (j : Fin k) :
    slot (interactionRate θ B) μ j minimum = 1 - θ * bearing B (strength μ) j := by
  obtain ⟨S,hs,hj⟩ := cov j
  rw [slot_eval d hs hj h min_gauge e,at_bearing d hs hj,← tensor_same]
  simp only [single_min h.1]
  have c := many_ct (u:= fun _ => fun p => |mag p|) (fun _ => mag_ct.abs) (S.erase j)
  have m := tensor_mean (D:=fun _ : Fin k => av μ) (fun _ => av_mean μ)
  erw [m.sub continuous_const (continuous_const.mul c),m.const,m.left _ c,
    many_eval (fun _ => av_mean μ) (u:=fun _ => fun p => |mag p|) (fun _ => mag_ct.abs)]
  rw [prod_const,card_erase_of_mem hj]
  rfl

theorem strength_next (d : System B) (cov : Covers B) (h : θ ∈ Set.Ico (0:ℝ) 1)
    (e : Bary prior μ) (ht : 0 ≤ t) :
    strength (response prior (interactionRate θ B) t 0 μ) ≤
      1 - exp (-(t * θ * influence B (strength μ))) := by
  let L := messages t (interactionRate θ B) μ
  have he : L minimum - mass L = -(t * θ * influence B (strength μ)) := by
    change t * ∑ j, slot _ μ j minimum - mass (messages t (interactionRate θ B) μ) = _
    rw [messages_mass]
    simp only [min_slot d cov h e,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,sum_bearing]
    ring
  obtain ⟨_,hb,hw⟩ := finite_cap _ (fun z => (table_pos h B z).le)
  rw [response,zero_add,← he]
  exact output_strength (messages_valid hb hw ht μ) (drift_one d cov h e t)

end
end Selection.Extremes
