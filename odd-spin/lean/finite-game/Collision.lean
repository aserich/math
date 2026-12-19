import Resample

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {p n : ℕ}

abbrev Labels (n p : ℕ) := Fin (p+1) → Site n

def hit (i j : Fin (p+1)) (v : Labels n p) : ℝ :=
  if j = i then 0 else if v i = v j then 1 else 0

lemma hit_ge (i j : Fin (p+1)) (v : Labels n p) : 0 ≤ hit i j v := by
  unfold hit; split_ifs <;> norm_num

lemma hit_expect (hn : 0 < n) (i j : Fin (p+1)) :
    FiniteLaw.uniform.expect (hit (n:=n) i j) ≤ 1/n := by
  unfold hit
  by_cases h : j=i
  · simp [h]
  · have hh := FiniteLaw.expect_pi_pair (fun _ : Fin (p+1) =>
      (FiniteLaw.uniform : FiniteLaw (Site n))) i j h
      (fun a b => if a=b then 1 else 0)
    rw [FiniteLaw.pi_uniform] at hh
    have hu (a : Site n) :
        FiniteLaw.uniform.expect (fun b => if a=b then 1 else 0) = 1/(n:ℝ) := by
      rw [FiniteLaw.expect_uniform]
      simp [Site,max_eq_left (show 1 ≤ n from hn)]
    simp_rw [hu,FiniteLaw.expect_const] at hh
    simp only [h,ite_false]
    exact hh.le

lemma union_hits (v : Labels n p) :
    1-indicator Function.Injective v ≤ ∑ i, ∑ j, hit i j v := by
  classical
  by_cases h : Function.Injective v
  · simp only [indicator,h,ite_true,sub_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hit_ge _ _ _
  · simp only [indicator,h,ite_false,sub_zero]
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,hij,hne⟩ := h
    have hh : hit i j v ≤ ∑ i, ∑ j, hit i j v :=
      (Finset.single_le_sum (f:=fun j => hit i j v) (fun _ _ => hit_ge _ _ _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j, hit i j v)
          (fun _ _ => Finset.sum_nonneg fun _ _ => hit_ge _ _ _) (Finset.mem_univ i))
    simpa [hit,Ne.symm hne,hij] using hh

lemma collision_prob (p : ℕ) (hn : 0 < n) :
    1 - (FiniteLaw.uniform : FiniteLaw (Labels n p)).expect (indicator Function.Injective)
      ≤ ((p:ℝ)+1)^2/n := by
  have hh := (FiniteLaw.uniform : FiniteLaw (Labels n p)).expect_mono union_hits
  simp only [FiniteLaw.expect_const,FiniteLaw.expect_sub,FiniteLaw.expect_fintype_sum] at hh
  refine hh.trans ((Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => hit_expect hn i j))).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  exact le_of_eq (by ring)

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
