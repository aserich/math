module
public import Bethe.OrderIdentity

@[expose] public section
namespace Bethe.Five
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Labels
variable {T : Tree} {v : T.V} {i j n : ℕ}


theorem hc : (0:ℝ) < 1/2 := by norm_num

def uniform (T : Tree) := ∀ v, ∀ i ∈ T.ports v, T.w v i = 3/4

theorem theta_eq : theta (1/2) (3/4) = 1/3 := by norm_num [theta]

theorem prob_unit (T : Tree) (n : ℕ) (v : T.V) (i : ℕ) :
    UnitProb (T.probability hc n v i) := ⟨measureReal_nonneg,measureReal_le_one⟩

theorem loss_unit (T : Tree) (n : ℕ) (v : T.V) (i : ℕ) :
    UnitProb (theta (1/2) (T.w v i) * T.flip (T.probability hc n) v i) :=
  ⟨mul_nonneg (theta_unit hc (T.hw _ _)).1 (prob_unit _ _ _ _).1,
   (mul_le_of_le_one_left (prob_unit _ _ _ _).1 (theta_unit hc (T.hw _ _)).2).trans (prob_unit _ _ _ _).2⟩

theorem union_bound {a : ℕ → ℝ} (h : ∀ i, UnitProb (a i)) (s : Finset ℕ) :
    1 - ∏ i ∈ s, (1-a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j u hj ih =>
    rw [prod_insert hj,sum_insert hj]
    have he : (∏ i ∈ u, (1-a i)) ≤ 1 :=
      prod_le_one₀ (fun i _ => sub_nonneg.mpr (h i).2) (fun i _ => sub_le_self _ (h i).1)
    linarith only [ih,mul_le_mul_of_nonneg_left he (h j).1]

theorem one_step (hw : uniform T) (n : ℕ) (v : T.V) {i : ℕ} (hi : i ∈ T.ports v)
    {p : ℝ} (h : ∀ j ∈ T.ports v, T.flip (T.probability hc n) v j ≤ p) :
    T.probability hc (n+1) v i ≤ ((T.degree v-1:ℕ):ℝ) * (1/3*p) := by
  rw [prob_step,young]
  refine (union_bound (loss_unit T n v) ((T.ports v).erase i)).trans ?_
  have he : ∀ j ∈ (T.ports v).erase i,
      theta (1/2) (T.w v j) * T.flip (T.probability hc n) v j ≤ 1/3*p := by
    intro j hj
    have hh := (mem_erase.mp hj).2
    rw [hw _ _ hh,theta_eq]
    exact mul_le_mul_of_nonneg_left (h _ hh) (by norm_num)
  simpa [card_erase_of_mem hi,degree] using sum_le_sum he

def alternate (T : Tree) := ∀ v, ∀ i ∈ T.ports v,
  (T.degree v-1)*(T.degree (T.move v i)-1) = 7

theorem two_steps (hw : uniform T) (ha : alternate T)
    (n : ℕ) {p : ℝ} (h : ∀ v, ∀ i ∈ T.ports v, T.probability hc n v i ≤ p)
    (v : T.V) (i : ℕ) (hi : i ∈ T.ports v) :
    T.probability hc (n+2) v i ≤ 7/9*p := by
  have hd : 0 < T.degree v-1 := Nat.pos_of_ne_zero (fun he => by
    have hh := ha v i hi;rw [he,zero_mul] at hh; contradiction)
  let a := ((T.degree v-1:ℕ):ℝ)
  have he : 0 < a := Nat.cast_pos.mpr hd
  refine (one_step hw (n+1) v hi (p:=7/a*(1/3*p)) ?_).trans_eq ?_
  · intro j hj
    have hh : ((T.degree (T.move v j)-1:ℕ):ℝ) = 7/a := by
      rw [eq_div_iff he.ne',mul_comm]
      dsimp [a]
      exact_mod_cast ha v j hj
    rw [← hh]
    exact one_step hw n _ (T.incidence _ _ hj) (fun k hk =>
      h _ _ (T.incidence _ _ hk))
  change a * (1/3*(7/a*(1/3*p))) = _
  field_simp
  ring

end
end Bethe.Five
