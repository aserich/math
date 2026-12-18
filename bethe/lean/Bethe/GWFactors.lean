module
public import Bethe.GWBP

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Channel
variable {W c w u v x y : ℝ}

theorem k_eq (hc : 0 < c) (u : ℝ) : k c u = (1-spin c u)/c := by
  unfold k spin
  field_simp
  ring

theorem pair_eq (hc : 0 < c) (w u v : ℝ) :
    pairLog c w u v = log (M c w (spin c u) (spin c v)) := by
  rw [pairLog,k_eq hc,k_eq hc,show ℓ = spin from rfl,M,same]
  congr 4
  field_simp

theorem pair_bound (hc : 0 < c) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pairLog c w u v ∈ Set.Icc (0:ℝ) w := by
  rw [pair_eq hc]
  have h₀ := spin_allowed hc hu
  have h₁ := spin_allowed hc hv
  have hM := pos hc hw (h₀.unit hc) (h₁.unit hc)
  refine ⟨log_nonneg (le_add_of_nonneg_right (mul_nonneg hw
    (same_nonneg hc (h₀.unit hc) (h₁.unit hc)))),(log_le_sub_one_of_pos hM).trans ?_⟩
  rw [M,add_sub_cancel_left]
  exact mul_le_of_le_one_right hw ((same_le hc (h₀.unit hc) h₁).trans h₁.2)

theorem spin_product (hc : 0 < c) (hw : 0 ≤ w) (u v : ℝ) :
    spin c (u + g c w v) * M c w (spin c u) (spin c v) =
      spin c u * plus w (spin c v) := by
  have hm := shift_mul hc hw (spin_unit hc v)
  rw [← g_shift hc hw v] at hm
  rw [Channel.split]
  have he : spin c (u + g c w v) *
      (spin c u * plus w (spin c v) + (1-spin c u)*minus c w (spin c v)) =
      spin c u * plus w (spin c v) := by
    rw [← hm]
    generalize minus c w (spin c v) = a
    generalize g c w v = b
    unfold spin
    rw [exp_add]
    field_simp
    ring
  exact he

theorem pair_fit (hc : 0 < c) (hw : 0 ≤ w) (u v : ℝ) :
    Fit c w (spin c (u+g c w v)) (spin c (v+g c w u)) (spin c u) (spin c v) :=
  ⟨spin_unit hc u,spin_unit hc v,spin_product hc hw u v,
    by rw [Channel.symm];exact spin_product hc hw v u⟩

def contribution (c w x u : ℝ) := log (minus c w (spin c u)) + x*g c w u

theorem contribution_bound (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hu : 0 ≤ u) :
    contribution c w x u ∈ Set.Icc (0:ℝ) w := by
  have he := spin_allowed hc hu
  have h₀ := g_nn hc hw hu
  refine ⟨add_nonneg (log_nonneg (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hw (sub_nonneg.mpr he.2)) hc.le))) (mul_nonneg hx.1 h₀),?_⟩
  unfold contribution
  refine (add_le_add le_rfl (mul_le_of_le_one_left h₀ hx.2)).trans ?_
  rw [g_shift hc hw,shift_eq hc hw (he.unit hc),add_sub_cancel]
  exact (log_le_sub_one_of_pos (plus_pos hw (he.unit hc))).trans
    (by rw [plus,add_sub_cancel_left];exact mul_le_of_le_one_right hw he.2)

theorem edge_identity (hc : 0 < c) (hw : 0 ≤ w)
    (hx : x = spin c (u+g c w v)) (hy : y = spin c (v+g c w u)) :
    K c w x y = contribution c w x v + contribution c w y u -
      pairLog c w u v - log (1+w) := by
  subst x y
  rw [K,Fit.exact_L hc hw (pair_fit hc hw u v),pair_eq hc,contribution,contribution,
    g_shift hc hw u,g_shift hc hw v]

end
end Bethe.GW
