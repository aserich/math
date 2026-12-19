module

public import Capacity.CheckInfo
public import Capacity.CheckZ
public import Capacity.Gate

/-! The two groups at a physical row. False denotes a punctured socket.
True denotes a visible socket. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Ch
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev reply (x : I → BC) (a : I) := check (fun i : {j // j ≠ a} ↦ x i)

theorem reply_mono {x y : I → BC} (h : x ≤ y) (i : I) : reply x i ≤ reply y i :=
  check_mono (fun j ↦ h j)

theorem check_step {x y : I → BC} (h : x ≤ y) :
    (∑ i, ((reply y i).gain fair (y i) - (reply y i).gain fair (x i))) ≤
      (check y).residual fair - (check x).residual fair := by
  apply patching (fun u ↦ (check u).residual fair) x y h
  intro i u v hu _ hx hy he
  have hc : reply u i = reply v i :=
    congrArg check (funext fun j : {j // j ≠ i} ↦ he j j.property)
  have h1 : (reply u i).gain fair (x i) + (reply u i).residual fair =
      (check u).residual fair := row_spectrum u i (x i) hx
  have h2 : (reply v i).gain fair (y i) + (reply v i).residual fair =
      (check v).residual fair := row_spectrum v i (y i) hy
  rw [← hc] at h2
  linarith only [mixed fair (reply_mono hu i) (h i),h1,h2]

end Ch

abbrev Port := Bool × Fin 16
abbrev PairList := Bool → BC

namespace Row
def incoming (x : PairList) (j : Port) := x j.1
def cost (x : PairList) := (Ch.check (incoming x)).residual fair
def out (x : PairList) (q : Bool) :=
  Ch.mix (FD.unif (Fin 16)) (fun a ↦ Ch.reply (incoming x) (q,a))

theorem mono {x y : PairList} (h : x ≤ y) : out x ≤ out y :=
  fun _ ↦ Ch.mix_mono _ fun _ ↦ Ch.reply_mono (x:=incoming x) (y:=incoming y) (fun j ↦ h j.1) _

theorem upper (x : PairList) {r : ℝ} (h : ∀ q,(x q).Z ≤ r) (q : Bool) :
    (out x q).Z ≤ 31*r := by
  rw [out,Ch.Z_mix]
  refine FD.le _ fun a ↦ (Ch.Z_check_high _).trans ?_
  have hh : Fintype.card {j : Port // j ≠ (q,a)} = 31 := by
    rw [Fintype.card_subtype_compl]
    simp [Port]
  have ht := sum_le_card_nsmul (univ : Finset {j : Port // j ≠ (q,a)})
    (fun j ↦ (incoming x j).Z) r (fun j _ ↦ h j.val.1)
  simpa only [card_univ,hh,nsmul_eq_mul,Nat.cast_ofNat] using ht

theorem lower (x : PairList) (b q : Bool) : (x b).Z ≤ (out x q).Z := by
  rw [out,Ch.Z_mix]
  refine FD.ge _ fun a ↦ ?_
  have he : (b,a+1) ≠ (q,a) := by
    intro hab
    have hg : a+1 = a := congrArg Prod.snd hab
    simp at hg
  exact Ch.Z_check_low (fun j : {j : Port // j ≠ (q,a)} ↦ incoming x j) ⟨(b,a+1),he⟩

theorem product (f : Bool → ℝ) : ∏ j : Port, f j.1 = (f false)^16 * (f true)^16 := by
  rw [Fintype.prod_prod_type]
  simp [mul_comm]

theorem cut_product (f : Bool → ℝ) (q : Bool) (a : Fin 16) :
    (∏ j : {j : Port // j ≠ (q,a)}, f j.val.1) =
      (f false)^(if q then 16 else 15) * (f true)^(if q then 15 else 16) := by
  let g (j : Port) := if j = (q,a) then (1:ℝ) else f j.1
  have hh : (∏ j : {j : Port // j ≠ (q,a)}, f j.val.1) = ∏ j : Port, g j := by
    rw [← mul_prod_erase univ g (mem_univ (q,a)),
      show g (q,a) = 1 by simp [g],one_mul]
    rw [← Finset.prod_subtype (univ.erase (q,a))
      (show ∀ j, j ∈ univ.erase (q,a) ↔ j ≠ (q,a) from by simp) (fun j ↦ f j.1)]
    exact prod_congr rfl fun j hj ↦ (ite_eq_right (mem_erase.mp hj).1).symm
  have ha (t : ℝ) : (∏ j : Fin 16, if j = a then 1 else t) = t^15 := by
    let h (j : Fin 16) := if j = a then 1 else t
    rw [← mul_prod_erase _ h (mem_univ a), show h a = 1 by simp [h],one_mul]
    have hx : ∏ j ∈ univ.erase a,h j = ∏ _j ∈ univ.erase a,t :=
      prod_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
    rw [hx,prod_const,card_erase_of_mem (mem_univ _)]
    simp
  rw [hh,Fintype.prod_prod_type]
  cases q <;> simp [g,ha,mul_comm]

theorem cost_eq (x : PairList) :
    cost x = parityH (x false).spectrum (x true).spectrum 16 16 := by
  refine HasSum.unique ((Ch.residual_spectrum (incoming x)).congr_fun ?_)
    (parityH_series _ _ _ _)
  intro j
  unfold incoming
  rw [product (fun q ↦ moment (x q).spectrum j)]

theorem rest_eq (x : PairList) (q : Bool) (a : Fin 16) :
    (Ch.reply (incoming x) (q,a)).residual fair =
    parityH (x false).spectrum (x true).spectrum
      (if q then 16 else 15) (if q then 15 else 16) := by
  refine HasSum.unique ((Ch.residual_spectrum
    (fun j : {j : Port // j ≠ (q,a)} ↦ incoming x j)).congr_fun ?_) (parityH_series _ _ _ _)
  intro j
  unfold incoming
  rw [cut_product (fun q ↦ moment (x q).spectrum j)]

theorem gain_eq (x : PairList) (q : Bool) :
    (out x q).gain fair (x q) = cost x -
    parityH (x false).spectrum (x true).spectrum
      (if q then 16 else 15) (if q then 15 else 16) := by
  rw [out,Ch.gain_mix]
  refine Eq.trans ?_ ((FD.unif (Fin 16)).const _)
  apply FD.agree
  intro a
  apply eq_sub_iff_add_eq.mpr
  rw [← rest_eq x q a]
  exact Ch.row_spectrum (incoming x) (q,a) _ rfl

theorem post_p (x : PairList) :
    ((x false).pair (out x false)).residual fair =
      uAfter (x false).spectrum (x true).spectrum := by
  have h := gain_eq x false
  rw [cost_eq, Ch.gain] at h
  norm_num at h
  rw [Ch.residual,uAfter,Ch.spectrum_H,Ch.residual]
  linarith only [h]

theorem post_v (x : PairList) :
    ((x true).pair (out x true)).residual fair =
      vAfter (x false).spectrum (x true).spectrum := by
  have h := gain_eq x true
  rw [cost_eq, Ch.gain] at h
  norm_num at h
  rw [Ch.residual,vAfter,Ch.spectrum_H,Ch.residual]
  linarith only [h]

theorem accounting (x : PairList) :
    cost x - ∑ q, 16 * (out x q).gain fair (x q) =
      totalCorrelation (x false).spectrum (x true).spectrum := by
  rw [Fintype.sum_bool,gain_eq,gain_eq,cost_eq]
  unfold totalCorrelation uAfter vAfter
  simp only [Bool.false_eq_true,ite_true,ite_false]
  ring

theorem comparison {x y : PairList} (h : x ≤ y) :
    (∑ q, 16*((out y q).gain fair (y q) - (out y q).gain fair (x q))) ≤ cost y-cost x := by
  have he : incoming x ≤ incoming y := fun j ↦ h j.1
  refine le_trans (le_of_eq ?_) (Ch.check_step he)
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun q ↦ ?_
  rw [out,Ch.gain_mix,Ch.gain_mix,← FD.sub,FD.unif_E,Fintype.card_fin,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
  rfl

end Row
end
end Capacity

