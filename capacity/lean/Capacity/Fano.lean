module

public import Capacity.Physical

/-! Finite Fano bound with a tuple error event. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace FD
variable {A : Type} [Fintype A]

theorem fano (p : FD A) (a : A) :
    p.ent ≤ 1 + p.E (fun x ↦ flag (a ≠ x))*lb (Fintype.card A) := by
  classical
  let e (x : A) := decide (a ≠ x)
  let r := p.map e
  have he : r.ent ≤ 1 := (FD.ent_le r).trans_eq (by simp)
  have hc : p.ent = r.ent + r.E (fun b ↦ (p.fibre e b).ent) := by
    have hu := p.chain (fun x ↦ pure (e x))
    simp only [ent_pure,const,add_zero] at hu
    exact hu
  let w (b : Bool) : ℝ := if b then 1 else 0
  have h0 (hr : 0 < r false) : p.fibre e false = pure a := by
    apply ext_E
    intro f
    rw [pure_E,← (p.fibre e false).const (f a)]
    refine agree_pos _ fun x hx ↦ ?_
    have h := p.fibre_pos e hr hx
    simp [e] at h
    rw [h]
  have hb : r.E (fun b ↦ (p.fibre e b).ent) ≤ r.E w * lb (Fintype.card A) := by
    rw [← mul_right]
    apply mono_pos
    intro b hr
    cases b
    · simp [w,h0 hr]
    simpa [w] using (ent_le (p.fibre e true))
  have hw : r.E w = p.E (fun x ↦ flag (a ≠ x)) := by
    rw [show r = p.map e from rfl,map_E]
    exact agree _ fun _ ↦ by simp [e,w,flag]
  rw [hc,← hw]
  exact add_le_add he hb

end FD

namespace Ch
variable {A : Type} [Fintype A]

theorem fano (Q : Ch A) (p : FD A) (read : Q.Y → A) :
    Q.residual p ≤ 1 + p.E (fun a ↦ (Q.law a).E fun y ↦ flag (read y ≠ a)) *
      lb (Fintype.card A) := by
  rw [residual_post,p.disintegrate Q.law (fun a y ↦ flag (read y ≠ a))]
  refine (FD.mono _ (fun y ↦ FD.fano (p.post Q.law y) (read y))).trans_eq ?_
  rw [FD.add,FD.const,FD.mul_right]

end Ch

namespace MAC
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {X : ι → Type} [∀ i,Fintype (X i)] (m : ι → ℕ)

def bitsLaw : Product (fun i ↦ Bits (m i)) := fun _ ↦ FD.unif _
omit [Fintype ι] [DecidableEq ι] in
theorem bits_ent (i : ι) : (bitsLaw m i).ent = m i := by
  rw [bitsLaw,FD.ent_unif,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,lb_pow,lb_two,mul_one]

theorem bits_total : (FD.pi (bitsLaw m)).ent = ∑ i,(m i:ℝ) := by
  simp only [FD.ent_pi,bits_ent]

theorem payload_log : lb (Fintype.card (Net.Payload m)) = ∑ i,(m i:ℝ) := by
  rw [← FD.ent_unif,← FD.unif_pi (A:=fun i ↦ Bits (m i))]
  exact bits_total m

theorem bits_conditional (S : Finset ι) :
    (FD.pi (bitsLaw m)).ent - ((FD.pi (bitsLaw m)).map (other S)).ent = ∑ i ∈ S,(m i:ℝ) := by
  have he : (FD.pi (bitsLaw m)).map (other S) =
      FD.pi (fun i : {j // j ∉ S} ↦ bitsLaw m i.val) :=
    FD.pi_restrict (bitsLaw m) (fun i ↦ i ∉ S)
  rw [bits_total,he,FD.ent_pi]
  simp only [bits_ent]
  rw [← Finset.sum_subtype (univ.filter fun i ↦ i ∉ S)
    (show ∀ x,x ∈ univ.filter (fun i ↦ i ∉ S) ↔ x ∉ S from by simp) (fun i ↦ (m i:ℝ))]
  have hh := sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ S) (fun i ↦ (m i:ℝ))
  rw [show univ.filter (fun i ↦ i ∈ S) = S from by ext;simp] at hh
  exact sub_eq_of_eq_add hh.symm

def through (W : Ch (Input X)) (E : Encoder X J m) : Ch (Net.Payload m) :=
  Ch.table fun b ↦ physical W E b

omit [∀ i,Fintype (X i)] in
theorem bits_fano (W : Ch (Input X)) (E : Encoder X J m) (read : (J → W.Y) → Net.Payload m)
    (S : Finset ι) :
    (∑ i ∈ S,(m i:ℝ)) ≤ cut (through m W E) (bitsLaw m) S +
      (1+error W E read * ∑ i,(m i:ℝ)) := by
  let p := FD.pi (bitsLaw m)
  let Q := through m W E
  let x := Ch.see (other (X:=fun i ↦ Bits (m i)) S)
  have h := Ch.fano Q p read
  have hw : p = FD.unif (Net.Payload m) := FD.unif_pi (A:=fun i ↦ Bits (m i))
  have hb : Q.residual p ≤ 1+error W E read * ∑ i,(m i:ℝ) := by
    rw [← payload_log]
    refine le_trans h (le_of_eq ?_)
    rw [hw]
    rfl
  have he : p.ent - x.info p = ∑ i ∈ S,(m i:ℝ) := by
    rw [Ch.info_see]
    exact bits_conditional m S
  rw [← he]
  change p.ent-x.info p ≤ (x.pair Q).info p - x.info p+_
  rw [Ch.residual] at hb
  linarith only [hb,Ch.info_mono p (Ch.right x Q)]

end MAC
end
end Capacity

