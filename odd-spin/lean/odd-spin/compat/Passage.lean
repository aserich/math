-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PoissonGraph

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


variable {p b L N : ℕ}

lemma choose_rate (p : ℕ) {d : ℝ≥0} (hd : 0 < d) :
    ∃ (R : Rate p) (b : ℕ), 0 < b ∧ density R b = d := by
  obtain ⟨b,hb⟩ := exists_nat_gt (((p:ℝ)+1) * d)
  have hb' : (0:ℝ) < b := lt_trans (by positivity) hb
  let R : Rate p := ⟨(d:ℝ) / b, by positivity, by rw [← mul_div_assoc,div_le_iff₀ hb',one_mul]; exact hb.le⟩
  refine ⟨R,b,by exact_mod_cast hb',?_⟩
  exact NNReal.eq (div_mul_cancel₀ _ hb'.ne')

lemma penalty_vanish : Tendsto (fun n : ℕ => scoreScale n / n) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ) ^ (-(1/4:ℝ)) = _
  rw [show -(1/4:ℝ) = 3/4-1 by norm_num,Real.rpow_sub (by positivity : (0:ℝ) < n),Real.rpow_one]
  rfl

lemma poisson_vanish (d : ℝ≥0) : Tendsto (fun n : ℕ => √((d:ℝ)*n) / n) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := √(d:ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change √(d:ℝ) / √(n:ℝ) = _
  rw [Real.sqrt_mul d.coe_nonneg]
  have h : (0:ℝ) < n := by positivity
  have hh := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt h.le]

lemma error_vanish (d : ℝ≥0) (B C : ℝ) :
    Tendsto (fun n : ℕ => (3*scoreScale n + C + 2*B*√((d:ℝ)*n)) / n) atTop (𝓝 0) := by
  have he := ((penalty_vanish.const_mul 3).add
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))).add
    ((poisson_vanish d).const_mul (2*B))
  simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using he

theorem eventual_moves (F : Table κ p) {B ε : ℝ} (hb : 0 ≤ B) (b : ℕ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ N in atTop, MoveProperty L N (2*B*b) (2*B) F ε := by
  have ha := uniform_move (embedFrame blank) (embed_supported blank)
    (fun L N => blank_ctrl L N (show 0 ≤ 2*B*b by positivity))
    (show 0 ≤ 2*B by positivity) F he
  filter_upwards [ha] with L hl
  obtain ⟨a,ht⟩ := eventually_atTop.mp hl
  refine eventually_atTop.mpr ⟨a+1,?_⟩
  rintro (_|n) hn
  · omega
  · exact ht n (by omega)

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
