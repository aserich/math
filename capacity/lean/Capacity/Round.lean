module

public import Capacity.Dominance

/-! Integer frequency tables and their realization by deterministic
maps of uniform labels. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

def share (h : ℕ) : ℝ := h / ((h:ℝ)+1)
theorem share_range (h : ℕ) : share h ∈ Set.Ico (0:ℝ) 1 := by
  unfold share
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem share_pos {h : ℕ} (hh : 0 < h) : 0 < share h := by unfold share; positivity
theorem share_loss {r : ℝ} {h : ℕ} (hr : r ≤ (h:ℝ)+1) : r-1 ≤ share h * r := by
  unfold share
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

@[ext] structure Freq (A : Type) [Fintype A] (D : ℕ) where
  count : A → ℕ
  total : ∑ x,count x = D

namespace Freq
variable {A J : Type} [Fintype A] [Fintype J] {D : ℕ}

theorem le (p : Freq A D) (x : A) : p.count x ≤ D :=
  (single_le_sum (f:=p.count) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans_eq p.total

def vec (p : Freq A D) (x : A) : Fin (D+1) := ⟨p.count x,Nat.lt_succ_iff.mpr (p.le x)⟩
theorem inj : Function.Injective (vec (A:=A) (D:=D)) :=
  fun _ _ he ↦ Freq.ext (funext fun x ↦ congrArg Fin.val (congrFun he x))

instance : Fintype (Freq A D) := by classical exact Fintype.ofInjective vec inj

theorem size (A : Type) [Fintype A] (D : ℕ) :
    Fintype.card (Freq A D) ≤ (D+1)^Fintype.card A := by
  classical
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective (vec (A:=A) (D:=D)) inj

variable [NeZero D]
def law (p : Freq A D) : FD A where
  mass x := (p.count x:ℝ)/D
  nn _ := by positivity
  total := by rw [← sum_div,← Nat.cast_sum,p.total,div_self (Nat.cast_ne_zero.mpr (NeZero.ne D))]

def bins (p : Freq A D) (hc : Fintype.card J = D) : J ≃ Σ x,Fin (p.count x) :=
  Fintype.equivOfCardEq (by simp [hc,Fintype.card_sigma,p.total])

def shape (p : Freq A D) (hc : Fintype.card J = D) (j : J) := (p.bins hc j).1

theorem induced [Nonempty J] (p : Freq A D) (hc : Fintype.card J = D) :
    (FD.unif J).map (p.shape hc) = p.law := by
  apply FD.ext_E
  intro f
  rw [FD.map_E,FD.unif_E,hc]
  unfold shape
  rw [Equiv.sum_comp (p.bins hc) (fun z ↦ f z.1),Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,FD.E,law,Finset.sum_div,
    div_mul_eq_mul_div]

omit [NeZero D] in
theorem ceiling (p : FD A) {h : ℕ} (hs : (h+1)*Fintype.card A ≤ D) :
    (∑ x, (⌊(D:ℝ)*share h*p x⌋₊+1)) ≤ D := by
  have ht : ((h:ℝ)+1)*Fintype.card A ≤ D := by exact_mod_cast hs
  have he : (D:ℝ)*share h + Fintype.card A ≤ D := by
    unfold share
    rw [← mul_div_assoc,div_add',div_le_iff₀ (by positivity)]
    · linarith
    positivity
  have hz : (∑ x, ((⌊(D:ℝ)*share h*p x⌋₊:ℝ)+1)) ≤ D := by
    refine le_trans (sum_le_sum (fun x _ ↦ add_le_add_left
      (Nat.floor_le (show 0 ≤ (D:ℝ)*share h*p x from
        mul_nonneg (mul_nonneg (by positivity) (share_range h).1) (p.nn x))) (1:ℝ))) ?_
    rw [sum_add_distrib,← mul_sum,p.total,mul_one,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact he
  exact_mod_cast hz

def upward [DecidableEq A] (p : FD A) {h : ℕ} (hs : (h+1)*Fintype.card A ≤ D)
    (x₀ : A) : Freq A D :=
  let c (x : A) := ⌊(D:ℝ)*share h*p x⌋₊+1
  { count := fun x ↦ c x + if x = x₀ then D-∑ y,c y else 0
    total := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
      exact Nat.add_sub_of_le (ceiling p hs) }

theorem upward_le [DecidableEq A] (p : FD A) {h : ℕ} (hs : (h+1)*Fintype.card A ≤ D)
    (x₀ x : A) : share h*p x ≤ (upward p hs x₀).law x := by
  let c (x : A) := ⌊(D:ℝ)*share h*p x⌋₊+1
  have hu : (D:ℝ)*share h*p x ≤ c x := by
    unfold c
    push_cast
    exact (Nat.lt_floor_add_one _).le
  change _ ≤ ((upward p hs x₀).count x:ℝ)/D
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos D)),mul_comm]
  rw [mul_assoc] at hu
  exact hu.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem exists_round (p : FD A) {h : ℕ} (hs : (h+1)*Fintype.card A ≤ D) :
    ∃ r : Freq A D,∀ x,share h*p x ≤ r.law x := by
  classical
  obtain ⟨x₀,_⟩ := p.exists_pos
  exact ⟨upward p hs x₀,upward_le p hs x₀⟩

end Freq
end
end Capacity

