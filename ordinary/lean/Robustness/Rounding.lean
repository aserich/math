module
public import Robustness.Radius

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

variable {I : Type*} [Fintype I] [DecidableEq I] {w p z : Tuple V I → ℝ} {a b : ℝ}

theorem row_mass (r : V) (hz : Statement.admissible z) :
    (∑ e, z e) = (Fintype.card I:ℝ) := by
  calc
    _ = ∑ i : I, ∑ e, if e r = i then z e else 0 := by rw [sum_comm];simp
    _ = _ := by simp [hz.2]

theorem half_distance (r : V) (hz : Statement.admissible z) (hp : Statement.admissible p)
    (e : Tuple V I) : 2 * |z e - p e| ≤ distance z p := by
  let f := fun u => z u - p u
  have he : ∑ u, f u = 0 := by
    rw [show (∑ u, f u) = (∑ u, z u) - ∑ u, p u from sum_sub_distrib z p,
      row_mass r hz,row_mass r hp,sub_self]
  have hx := abs_sum_le_sum_abs f (univ.erase e)
  rw [sum_erase_eq_sub (mem_univ e),he,zero_sub,abs_neg] at hx
  have hh : distance z p = (∑ u ∈ univ.erase e, |f u|) + |f e| :=
    (sum_erase_add _ _ (mem_univ e)).symm
  rw [hh,two_mul]
  exact add_le_add_left hx _

def Exact (r : V) (σ : Orders V I) (w : Tuple V I → ℝ) (u : ℝ) : Prop :=
  ∀ z, Statement.admissible z → value w (Statement.planted r σ) ≤ value w z + u →
    ∀ e, (1/2:ℝ) < z e ↔ ∀ v, σ v (e v) = σ r (e r)

theorem exact_of_secure (r : V) (σ : Orders V I) (ha : 0 ≤ a)
    (hs : Secure (Statement.planted r σ) w a) :
    Exact r σ w a := by
  intro z hz hgap e
  have he : |z e - Statement.planted r σ e| < 1/2 := by
    by_cases hn : z = Statement.planted r σ
    · rw [hn,sub_self,abs_zero];norm_num
    have hu := hs.2 z hz hn
    rw [value_sub] at hu
    have hd := half_distance r hz hs.1 e
    by_contra! h
    have ht := le_mul_of_one_le_right ha (show 1 ≤ distance z (Statement.planted r σ) by linarith)
    unfold distance at ht
    linarith only [hu,ht,hgap]
  have hi := abs_lt.mp he
  rw [Statement.planted] at hi
  split at hi
  · next h => exact iff_of_true (by linarith) h
  · next h => exact iff_of_false (by linarith) h


end
end RowLP.Stability
