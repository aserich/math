module
public import Bethe.GWCriterion
public import Mathlib.Probability.Independence.Integration

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open ProbabilityTheory

theorem iid_product {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (d : ℕ) {f : A → ℝ} (hf : Measurable f) :
    (∫ z, ∏ i ∈ range d, f (z i) ∂copies ℕ μ) = (∫ a, f a ∂μ)^d := by
  have hh : iIndepFun (fun (i : ℕ) (z : ℕ → A) => f (z i)) (copies ℕ μ) :=
    iIndepFun_infinitePi (P:=fun _ => μ) (X:=fun _ => f) fun _ => hf
  let I := range d
  have hi : iIndepFun (fun (i : I) (z : ℕ → A) => f (z i.val)) (copies ℕ μ) :=
    hh.precomp Subtype.val_injective
  have he := hi.integral_fun_prod_eq_prod_integral fun i =>
    (hf.comp (measurable_pi_apply i.val)).aestronglyMeasurable
  simp_rw [fun i => expectation (single μ i) hf] at he
  rw [prod_const,card_univ,Fintype.card_coe,show I.card = d from card_range d] at he
  refine Eq.trans ?_ he
  exact integral_congr_ae (Eventually.of_forall fun z => (I.prod_coe_sort (fun i => f (z i))).symm)

theorem product_skip {i d : ℕ} (hi : i < d) (f : ℕ → ℝ) :
    ∏ j ∈ (range d).erase i, f j = ∏ j ∈ range (d-1), f (skip i j) :=
  (prod_bij' (fun j _ => skip i j) (fun j _ => index i j)
    (fun _ hj => (skip_mem hi).mpr hj) (fun _ hj => index_mem hi hj)
    (fun j _ => index_skip i j) (fun _ hj => skip_index (mem_erase.mp hj).1)
    (fun _ _ => rfl)).symm

namespace Branch
open Bethe.Tree
variable {W c : ℝ} {D : Data W} (B : Branch D)

variable {w p : ℝ}

def count (t : Tip W) := (root t).1 - 1
theorem count_m : Measurable (count (W:=W)) :=
  meas_discrete (fun i => i-1) mroot.fst

def reach (p : ℝ) : ℕ → B.H → ℝ
  | 0 => fun _ => 1
  | n+1 => fun h => 1-∏ j ∈ range (count (B.tip h)), (1-p*reach p n (B.limbs h j).2)

theorem reach_m (p : ℝ) (n : ℕ) : Measurable (B.reach p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    rw [reach]
    exact meas_select (f:=fun h d => 1-∏ j ∈ range d, (1-p*B.reach p n (B.limbs h j).2))
      (fun d => measurable_const.sub (Finset.measurable_fun_prod _ fun j _ =>
        measurable_const.sub (measurable_const.mul (ih.comp (B.mlimb j).snd)))) (count_m.comp B.mtip)

theorem reach_unit (hp : UnitProb p) (n : ℕ) (h : B.H) : UnitProb (B.reach p n h) := by
  induction n generalizing h with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    rw [reach]
    exact ⟨sub_nonneg.mpr (prod_le_one₀ (fun i _ => (Growth.miss hp (ih _)).1)
      (fun i _ => (Growth.miss hp (ih _)).2)),sub_le_self _
        (prod_nonneg fun i _ => (Growth.miss hp (ih _)).1)⟩

def alive (p : ℝ) (n : ℕ) := ∫ h, B.reach p n h ∂B.ν

theorem reach_int (hp : UnitProb p) (n : ℕ) : Integrable (B.reach p n) B.ν :=
  int_bound (B.reach_m p n) fun h =>
    (abs_of_nonneg (B.reach_unit hp n h).1).trans_le (B.reach_unit hp n h).2

theorem alive_unit (hp : UnitProb p) (n : ℕ) : UnitProb (B.alive p n) :=
  ⟨integral_nonneg (fun h => (B.reach_unit hp n h).1),
    (integral_mono (B.reach_int hp n) (integrable_const 1)
      (fun h => (B.reach_unit hp n h).2)).trans_eq (by simp)⟩

theorem alive_zero (p : ℝ) : B.alive p 0 = 1 := by simp [alive,reach]

end Branch
end
end Bethe.GW
