module
public import Cycles.RoundLimit
public import Cycles.Tails

@[expose] public section
namespace Cycles.Ising
noncomputable section
open Finset Real Graph
open scoped Classical

structure Model where
  β : ℝ
  h : ℝ
  k : ℝ

variable (M : Model) (G : Graph)

/-- Minus and plus in increasing order. -/
def sign (x : Spin 1) : ℝ := if x = 0 then -1 else 1

theorem abs_sign (x : Spin 1) : |sign x| = 1 := by unfold sign; split <;> norm_num

theorem sign_mono : Monotone sign := by
  intro a b h
  unfold sign
  by_cases hb : b = 0
  · have ha := le_antisymm (h.trans_eq hb) (Fin.zero_le _)
    simp [ha,hb]
  rw [ite_eq_right hb]
  split <;> norm_num

def bond (x y : Spin 1) := M.β * sign x * sign y + M.k * (sign x + sign y)
def bound := |M.β| + 2*|M.k|
def energy (σ : G.V → Spin 1) :=
  (∑ v, M.h * sign (σ v)) + ∑ e, bond M (σ (G.left e)) (σ (G.right e))
def pressure := log (partition (energy M G)) / G.n

theorem bond_symm (x y : Spin 1) : bond M x y = bond M y x := by unfold bond; ring

theorem bond_bound (x y : Spin 1) : |bond M x y| ≤ bound M := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_sign,abs_sign,mul_one,mul_one,abs_mul,bound,mul_comm 2]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_sign,abs_sign]; norm_num))
    (abs_nonneg _)

theorem bond_super (h : 0 ≤ M.β) (a b c d : Spin 1) :
    bond M a b + bond M c d ≤ bond M (a ⊔ c) (b ⊔ d) + bond M (a ⊓ c) (b ⊓ d) := by
  rcases le_total a c with ha|ha <;> rcases le_total b d with hb|hb
  · rw [sup_eq_right.mpr ha,sup_eq_right.mpr hb,inf_eq_left.mpr ha,inf_eq_left.mpr hb,add_comm]
  · rw [sup_eq_right.mpr ha,sup_eq_left.mpr hb,inf_eq_left.mpr ha,inf_eq_right.mpr hb]
    unfold bond
    linarith only [mul_nonneg (mul_nonneg h (sub_nonneg.mpr (sign_mono ha)))
      (sub_nonneg.mpr (sign_mono hb))]
  · rw [sup_eq_left.mpr ha,sup_eq_right.mpr hb,inf_eq_right.mpr ha,inf_eq_left.mpr hb]
    unfold bond
    linarith only [mul_nonneg (mul_nonneg h (sub_nonneg.mpr (sign_mono ha)))
      (sub_nonneg.mpr (sign_mono hb))]
  rw [sup_eq_left.mpr ha,sup_eq_left.mpr hb,inf_eq_right.mpr ha,inf_eq_right.mpr hb]

theorem star_sum (f : G.V → ℝ) :
    (∑ v, (G.star v).card * f v) = ∑ e, (f (G.left e) + f (G.right e)) := by
  simp_rw [← nsmul_eq_mul,← sum_const,Graph.star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have hh (v : G.V) : (if G.hasEnd e v then f v else 0) =
      (if G.left e = v then f v else 0) + (if G.right e = v then f v else 0) := by
    by_cases h : G.left e = v
    · have h' : G.right e ≠ v := fun a => G.loopless e (h.trans a.symm)
      simp [hasEnd,h,h']
    simp [hasEnd,h]
  simp_rw [hh,sum_add_distrib]
  simp

/-- The extended Ising Hamiltonian with the degree-dependent field. -/
theorem degree_field (σ : G.V → Spin 1) :
    energy M G σ = (∑ e, M.β * sign (σ (G.left e)) * sign (σ (G.right e))) +
      ∑ v, (M.h + M.k*(G.star v).card)*sign (σ v) := by
  have he (v : G.V) : (M.h + M.k*(G.star v).card)*sign (σ v) =
      M.h*sign (σ v) + (G.star v).card*(M.k*sign (σ v)) := by ring
  simp_rw [he,energy,bond,mul_add,sum_add_distrib,star_sum G (fun v => M.k * sign (σ v)),sum_add_distrib]
  ring

theorem stable (F : Finset G.E) :
    |pressure M G - pressure M (G.retain F)| ≤ ((univ \ F).card:ℝ) / G.n * bound M := by
  let W (σ : G.V → Spin 1) (e : G.E) := bond M (σ (G.left e)) (σ (G.right e))
  have hs (σ : G.V → Spin 1) : energy M G σ - energy M (G.retain F) σ =
      ∑ e ∈ univ \ F, W σ e := by
    unfold energy
    change _ + (∑ e, W σ e) - (_ + ∑ e : ↥F, W σ e.val) = _
    rw [show (∑ e : ↥F, W σ e.val) = ∑ e ∈ F, W σ e from sum_attach F (W σ),add_sub_add_left_eq_sub]
    exact (eq_sub_of_add_eq (sum_sdiff (subset_univ F))).symm
  have hh (σ : G.V → Spin 1) :
      |energy M G σ - energy M (G.retain F) σ| ≤ ((univ \ F).card:ℝ)*bound M := by
    rw [hs]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e _ => bond_bound M _ _)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  unfold pressure
  rw [show (G.retain F).n = G.n from rfl,← sub_div,abs_div,abs_of_pos G.n_pos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (System.partition_stability hh) G.n_pos.le

end
end Cycles.Ising
