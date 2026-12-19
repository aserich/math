module
public import OddSpin.ClosedChord

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The stability criterion, with the intermediate law chosen inside the proof -/

open Set Moment OneStep
variable {x : Box forest} {a : ℝ} {k : ℕ} {m : Heat.Coeff} {δ : ℝ}

set_option maxHeartbeats 650000 in
lemma has_chord (A : Heat.Reference k) (hk : 2≤k) (ha : Tiny a)
    (hx : x ∈ domain) (hf : Same (R A.c a (x^k)) x)
    (hm : m.val ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ δ) (hn : Near x m A.q δ)
    (hz : proj (forestCut m) m x ∈ domain)
    (hz' : OneLevel (forestCut m) m (R A.c a ((proj (forestCut m) m x)^k))) :
    ∃ (f : Box forest → Replica.Tr → ℝ) (g : Box forest → Replica.Qu → ℝ),
      Chord (k+1) A.c a m A.q A.v δ (testError A.c) (A.c*73728)
        (forestCut m) (R A.c a) f g x := by
  let z := proj (forestCut m) m x
  have hz₁ := domain_pow hz k (by omega)
  have hx₁ := domain_pow hx k (by omega)
  have hw := hx.1.sub hz.1
  obtain ⟨t,ht,he⟩ := closed_chord A.hc.le ha hz₁ hx₁ hw
  let y := inter t (z^k) (x^k)
  have hy := domain_mix hz₁ hx₁ ht
  let q : Heat.Coeff := ⟨A.q^k,pow_nonneg A.hq.1.le k,pow_le_one₀ A.hq.1.le A.hq.2.le⟩
  have hv : A.c*q.val = A.v := A.cut
  have heq : Moment.segment (x^k) (z^k) t = y := by
    funext i u
    unfold Moment.segment y inter; ring
  have hp : 3 ≤ k+1 := by omega
  have hq : A.q ∈ Icc (0:ℝ) 1 := ⟨A.hq.1.le,A.hq.2.le⟩
  have hs := segment_near hp hq hx.1 hz.1 hn (near_proj _ hm hx.1 hd hn) ht
  rw [Nat.add_sub_cancel,heq] at hs
  have hh : 0 ≤ ((↑(k+1:ℕ):ℝ)-1)*δ := by rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]; positivity
  have hg := thermal_tests (q:=q) A.hc ha hy hm (hv.symm ▸ A.hv) hh hs
  rw [hv] at hg
  let r := R A.c a y
  refine ⟨fun _ => thirdTest r,fun _ => fourthTest r,
    hx.1,hn,hf,(mark A.hc.le ha hx₁).1,(mark A.hc.le ha hz₁).1,hz',fun _ _ _ => hg,?_⟩
  change |dot a (R A.c a (x^k) - R A.c a (z^k)) (x-z) -
    A.c*(∫ _ : ℝ, Replica.form (thirdTest r) (fourthTest r) (pair (x^k-z^k))
      (pair (x-z)) ∂Replica.unit)| ≤ _
  rw [test_form (mark A.hc.le ha hy).1 (hx₁.1.sub hz₁.1) hw,integral_const,probReal_univ,one_smul]
  exact he


end
end OddSpin.Layer
