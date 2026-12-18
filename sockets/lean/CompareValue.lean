import Order
open Selection Sockets Finset Filter Topology
noncomputable section
namespace Codes.Compare
variable {S Q : Type} [Fintype S] [Fintype Q] {k : ℕ} {a b ε : ℝ}
    {M : Model S Q k} {U : Rate S} {W : Rate (Config Q k)}
    {K : Rate (Config Q k)} 

theorem price_close (l : Chan K a) (r : Chan W b) (h : GainClose W K ε)
    (μ : Fin k → Trial Q) : |H W μ - H K μ| ≤ ε := by
  rw [H,H,← (inputs_mean μ).sub (edge_ct r.toRegular) (edge_ct l.toRegular)]
  exact (inputs_mean μ).bound ((edge_ct r.toRegular).sub (edge_ct l.toRegular))
    (fun u => h (joint u))

theorem msg_close (l : Chan K a) (r : Chan W b) (h : GainClose W K ε)
    (μ : Fin k → Trial Q) (i : Fin k) : GainClose (message W μ i) (message K μ i) ε := by
  intro p
  let f := fun u : Fin k → Selection.Dist Q => Function.update u i p
  have hc : Continuous f := by unfold f;fun_prop
  have hu := (edge_ct r.toRegular).comp hc
  have hv := (edge_ct l.toRegular).comp hc
  have he (A : Rate (Config Q k)) : gain (message A μ i) p = inputs μ (edge A ∘ f) := by
    simp only [Function.comp_def,f,testAt_gain]
    rfl
  rw [he,he,← (inputs_mean μ).sub hu hv]
  exact (inputs_mean μ).bound (hu.sub hv) (fun u => h (joint (f u)))

def loss (k : ℕ) (ε : ℝ) := (1 + k + |(k:ℝ)-1|)*ε

theorem score_close (l : Sound M a) (r : Chan U b) (s : Chan W b)
    (hu : GainClose U M.localObs ε) (hw : GainClose W M.factor ε)
    (μ : Fin k → Trial Q) :
    |J (modify M U W) (stage Q k 1) μ - J M (stage Q k 1) μ| ≤ loss k ε := by
  let N := modify M U W
  let t := stage Q k 1
  have hN := l.modify r s
  have hl := l.receive_chan (stage_allowed Q k l.ge ⟨zero_le_one,le_rfl⟩) μ
  have hr := hN.receive_chan (stage_allowed Q k r.ge ⟨zero_le_one,le_rfl⟩) μ
  have hh (i : Fin k) : GainClose (receive N t μ i) (receive M t μ i) ε := by
    apply GainClose.pullback (v:=M.port i)
    intro p
    change |(M.routing i).E (fun j => gain (sent N t μ j) p) -
      (M.routing i).E (fun j => gain (sent M t μ j) p)| ≤ ε
    rw [← Selection.Dist.sub]
    apply Selection.Dist.abs_bound
    intro j
    unfold t
    rw [sent_stage,sent_stage]
    exact msg_close l.fac s hw μ j p
  have hg := hu.both (GainClose.many (u:=fun _ => ε) hh r.ge l.ge hr hl)
    r l.loc (stack_chan r.ge hr) (stack_chan l.ge hl) M.prior
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
  have hp := price_close l.fac s hw μ
  change |(F N (sent N t μ) - ((k:ℝ)-1)*1*H W μ) -
    (F M (sent M t μ) - ((k:ℝ)-1)*1*H M.factor μ)| ≤ _
  rw [sub_sub_sub_comm,mul_one,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hg (mul_le_mul_of_nonneg_left hp (abs_nonneg _))).trans_eq
    (by unfold loss;ring)

theorem opt_close {c d : ℝ} (l : Sound M a) (r : Chan U b) (s : Chan W b)
    (hu : GainClose U M.localObs ε) (hw : GainClose W M.factor ε)
    (uo : Finer U M.localObs) (wo : Finer W M.factor)
    (hx : Maximum (modify M U W) (stage Q k 1) c) (hy : Maximum M (stage Q k 1) d) :
    |c-d| ≤ loss k ε := by
  obtain ⟨μ,hm,hc,_⟩ := id hx
  obtain ⟨ν,hn,hd,_⟩ := id hy
  have h1 := update_order l r s uo wo μ
  have h2 := update_order l r s uo wo ν
  rw [hm] at h1
  rw [hn] at h2
  have hj := hy.comparable l (stage_allowed Q k l.ge ⟨zero_le_one,le_rfl⟩) (.inl h1)
  have hk := hx.comparable (l.modify r s) (stage_allowed Q k r.ge ⟨zero_le_one,le_rfl⟩) (.inr h2)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (score_close l r s hu hw ν)).1],
    by linarith [(abs_le.mp (score_close l r s hu hw μ)).2]⟩
end Codes.Compare
