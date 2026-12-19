module

public import Capacity.Accounting

/-! Marginalization of the full check observation at a specified socket.
The normalized pair is calculated with the very same local input that
appears in the joint entropy. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Ch
variable {I : Type} [Fintype I] [DecidableEq I] (x : I → BC) (i : I)

abbrev others (i : I) := {j : I // j ≠ i}
abbrev afterPin (b : B₂) (a : others i → B₂) :=
  (Equiv.piSplitAt i (fun _ ↦ B₂)).symm (b,a)

omit [Fintype I] in
theorem at_pin (b : B₂) (a : others i → B₂) : afterPin i b a i = b :=
  congrArg Prod.fst ((Equiv.piSplitAt i (fun _ ↦ B₂)).apply_symm_apply (b,a))

omit [Fintype I] in
theorem off_pin (b : B₂) (a : others i → B₂) (j : others i) : afterPin i b a j = a j :=
  congrFun (congrArg Prod.snd ((Equiv.piSplitAt i (fun _ ↦ B₂)).apply_symm_apply (b,a))) j

theorem parity_pin (b : B₂) (a : others i → B₂) :
    par (afterPin i b a) = b + par a := by
  have he (v : I → B₂) : par v = v i + par (fun j : others i ↦ v j) := by
    unfold par
    rw [← sum_subtype (univ.erase i) (show ∀ j,j ∈ univ.erase i ↔ j ≠ i by simp) v]
    exact (add_sum_erase univ _ (mem_univ i)).symm
  rw [he,at_pin,funext (off_pin i b a)]

private theorem split_atom (p : FD B₂) (b : B₂) (f : B₂ → ℝ) :
    p.E (fun c ↦ if c=b then f c else 0) = p b*f b := by
  simp [FD.E,mul_ite]

theorem fibre_pin (b : B₂) (f : (I → B₂) → ℝ) :
    ((truth I).fibre (fun a ↦ a i) b).E f =
      (truth (others i)).E (fun a ↦ f (afterPin i b a)) := by
  let g (c : B₂) := ((truth I).fibre (fun a ↦ a i) c).E f
  let h (c : B₂) := (truth (others i)).E (fun a ↦ f (afterPin i c a))
  have hg (c : B₂) (p : FD (I → B₂)) :
      p.E (fun a ↦ if c=b then f a else 0) = if c=b then p.E f else 0 := by
    split <;> simp [*]
  have hh := (truth I).fibre_joint (fun a ↦ a i) (fun a c ↦ if c=b then f a else 0)
  rw [truth,FD.pi_marginal] at hh
  simp_rw [hg] at hh
  rw [FD.pi_split_E (fun _ : I ↦ fair) i] at hh
  have he (c : B₂) : (truth (others i)).E (fun a ↦
      if afterPin i c a i = b then f (afterPin i c a) else 0) = if c=b then h c else 0 := by
    simp_rw [at_pin]
    unfold h
    split <;> simp [*]
  change fair.E (fun c ↦ if c=b then g c else 0) =
    fair.E (fun c ↦ (truth (others i)).E (fun a ↦
      if afterPin i c a i = b then f (afterPin i c a) else 0)) at hh
  simp_rw [he] at hh
  rw [split_atom,split_atom] at hh
  exact mul_left_cancel₀ (by norm_num [fair,FD.unif] : fair b ≠ 0) hh

abbrev rowView := focus (truth I) (fun a ↦ a i) ((sensors x).pair (see par))

def unfoldView : (rowView x i).Y ≃ ((x i).pair (reply x i)).Y :=
  (Equiv.prodCongr (Equiv.piSplitAt i (fun j ↦ (x j).Y)) (Equiv.refl B₂)).trans
    (Equiv.prodAssoc _ _ _)

theorem view_law (b : B₂) :
    ((rowView x i).law b).map (unfoldView x i) = ((x i).pair (reply x i)).law b := by
  apply FD.ext_E
  intro f
  rw [FD.map_E,focus_law,FD.bind_E,fibre_pin]
  change (x i).Y × (Data (fun j : others i ↦ x j) × B₂) → ℝ at f
  change (truth (others i)).E (fun a ↦
    ((inputData x (afterPin i b a)).tensor (FD.pure (par (afterPin i b a)))).E
      (fun z ↦ f (unfoldView x i z))) =
    ((x i).law b |>.tensor ((reply x i).law b)).E f
  simp only [FD.tensor_E,FD.pure_E,parity_pin,reply,FD.bind_E,FD.map_E]
  rw [FD.swap ((x i).law b) (truth (others i))]
  apply FD.agree
  intro a
  let e := Equiv.piSplitAt i (fun j ↦ (x j).Y)
  let d := fun v : (x i).Y × Data (fun j : others i ↦ x j) ↦ f (v.1,v.2,b+par a)
  refine Eq.trans (FD.map_E (inputData x (afterPin i b a)) e d).symm ?_
  unfold inputData e
  rw [FD.pi_split]
  simp only [at_pin,off_pin,FD.tensor_E]
  rfl

theorem view_entropy :
    (rowView x i).residual fair = ((x i).pair (reply x i)).residual fair := by
  rw [residual,residual,info,info,← funext (view_law x i)]
  rw [FD.pay_relabel _ _ _ (unfoldView x i).injective]

end Ch

namespace Row

theorem actual_marginal (x : PairList) (q : Bool) (a : Fin 16) :
    (Ch.rowView (incoming x) (q,a)).residual fair = post x q := by
  rw [Ch.view_entropy]
  have hg := Ch.row_spectrum (incoming x) (q,a) (x q) rfl
  change (Ch.reply (incoming x) (q,a)).gain fair (x q) +
    (Ch.reply (incoming x) (q,a)).residual fair = cost x at hg
  rw [rest_eq] at hg
  have he : (Ch.reply (incoming x) (q,a)).gain fair (x q) = (out x q).gain fair (x q) := by
    rw [gain_eq]
    exact eq_sub_iff_add_eq.mpr hg
  unfold Ch.gain at he
  change ((x q).pair _).residual fair = ((x q).pair _).residual fair
  rw [Ch.residual,Ch.residual,sub_left_inj.mp he]

theorem actual_correlation (x : PairList) :
    corr x = (∑ j : Port,(Ch.rowView (incoming x) j).residual fair) -
      Ch.joint (incoming x) := by
  rw [total_correlation,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [actual_marginal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem equality_case (x : PairList) (he : excess x = 0) :
    (∀ b,out x b ≤ Ch.null B₂) ∨ ∀ b, Ch.full B₂ ≤ out x b := by
  by_cases h : ∀ b, (out x b).info fair = 0
  · left
    intro b
    apply Resolution.blind (x:=Resolution.const (out x b)) _ 0
    simp [Resolution.H,Resolution.const,Ch.residual,FD.ent_fair,h b]
  push Not at h
  obtain ⟨q,hq⟩ := h
  have hp := lt_of_le_of_ne (Ch.info_nonneg fair _) (Ne.symm hq)
  right
  intro b
  have hz := stable x q b
  rw [he,mul_zero] at hz
  have hh := nonpos_of_mul_nonpos_right hz hp
  have hs : (out x b).residual fair = 0 := by nlinarith only [hh]
  apply Ch.perfect
  nlinarith only [Ch.Z_entropy (out x b),hs]

/-- The parity lemma directly on the conditional entropies of the
individual coordinates and of their full vector in one experiment. -/
theorem parity_check (x : PairList) :
    let u := (Ch.rowView (incoming x) (false,0)).residual fair
    let v := (Ch.rowView (incoming x) (true,0)).residual fair
    let T := 16*u + 16*v - Ch.joint (incoming x)
    let Δ := T - (u+(1-u)*v)
    0 ≤ Δ ∧ (∀ q b,(1-(out x q).residual fair)*((out x b).residual fair)^2 ≤ 8192*Δ) ∧
    (Δ = 0 → (∀ b,out x b ≤ Ch.null B₂) ∨ ∀ b,Ch.full B₂ ≤ out x b) := by
  dsimp only
  rw [actual_marginal,actual_marginal,← total_correlation]
  refine ⟨excess_nn x,fun q b ↦ ?_,equality_case x⟩
  have h : 1 - (out x q).residual fair = (out x q).info fair := by
    rw [Ch.residual,FD.ent_fair]
    ring
  rw [h]
  exact stable x q b

end Row
end
end Capacity
