module
public import Extremes.Reliability

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))} {j : Fin k}
  {F : (Bool → ℝ) → ℝ}

theorem one_geom (θ : ℝ) (u : Fin k → Dist Bool) (S : Finset (Fin k)) (j : Fin k) :
    geometric (oneMessage θ S j u) =
    1 - fidelity (θ * ∏ i ∈ S.erase j, mag (u i)) := by
  unfold geometric oneMessage fidelity
  simp only [spin,↓reduceIte,Bool.false_eq_true,one_mul,neg_mul,mul_neg,sub_sub_cancel]
  congr 1
  ring

theorem single_gauge (h : θ ∈ Set.Ico (0:ℝ) 1) (u : Fin k → Dist Bool) (S : Finset (Fin k))
    (j : Fin k) : geometric (oneMessage θ S j u) ≤
      1 - fidelity θ * ∏ i ∈ S.erase j, fidelity (mag (u i)) := by
  have hh : ∀ i, |mag (u i)| ≤ 1 := fun i => mag_abs _
  rw [one_geom]
  apply sub_le_sub_left
  apply (mul_le_mul_of_nonneg_left (fid_product hh _) (fid_nn θ)).trans
  exact fid_times ((abs_of_nonneg h.1).trans_le h.2.le) (abs_many hh _)

theorem geo_slot (d : System B) (cov : Covers B) (h : θ ∈ Set.Ico (0:ℝ) 1)
    (e : Bary prior μ) (j : Fin k) :
    slot (interactionRate θ B) μ j geometric ≤
    1 - fidelity θ * bearing B (1-av μ spread) j := by
  obtain ⟨S,hs,hj⟩ := cov j
  rw [slot_eval d hs hj h geo_gauge e,at_bearing d hs hj,← tensor_same]
  let g (x : Dist Bool) := fidelity (mag x)
  have hc : Continuous g := fid_ct.comp mag_ct
  have c := many_ct (u:= fun _ => g) (fun _ => hc) (S.erase j)
  have m := tensor_mean (D:=fun _ : Fin k => av μ) (fun _ => av_mean μ)
  have cf : Continuous (fun u => geometric (oneMessage θ S j u)) :=
    geometric_ct.comp (oneMessage_ct _ _ _)
  have cg : Continuous fun u : Fin k → Dist Bool => 1 - fidelity θ * ∏ i ∈ S.erase j, g (u i) :=
    continuous_const.sub (continuous_const.mul c)
  apply (m.mono cf cg (fun u => single_gauge h u S j)).trans_eq
  erw [m.sub continuous_const (continuous_const.mul c),m.const,m.left _ c,
    many_eval (fun _ => av_mean μ) (u:=fun _ => g) (fun _ => hc)]
  rw [prod_const,card_erase_of_mem hj]
  unfold g
  rw [bias]

theorem spread_next (d : System B) (cov : Covers B) (h : θ ∈ Set.Ico (0:ℝ) 1)
    (e : Bary prior μ) (ht : 0 ≤ t) :
    av (response prior (interactionRate θ B) t 0 μ) spread ≤
      exp (-(t * fidelity θ * influence B (1-av μ spread))) := by
  obtain ⟨_,hb,hw⟩ := finite_cap _ (fun z => (table_pos h B z).le)
  rw [response,zero_add]
  apply (output_spread (messages_valid hb hw ht μ) (drift_one d cov h e t)).trans
  apply exp_le_exp.mpr
  rw [messages_mass]
  change t * ∑ j, slot _ μ j geometric - t * ↑k ≤ _
  apply (sub_le_sub (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j _ => geo_slot d cov h e j)) ht) (le_refl (t * ↑k))).trans_eq
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,sum_bearing]
  ring

end
end Selection.Extremes
