-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Extrema

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


variable {p L : ℕ}

lemma upper_bounded (d : ℝ≥0) (F : Table κ p) :
    IsBoundedUnder (· ≤ ·) atTop (upperValue d F) := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  refine ⟨B*(intensity p d:ℝ) + (intensity p d:ℝ)*B + (d:ℝ)*B,
    eventually_map.mpr (Eventually.of_forall fun l => ?_)⟩
  let q := zeroHierarchy (l+1)
  obtain ⟨v,_⟩ := best_direction F hf q q (show (0:ℝ) < 1 by norm_num)
  let _ : Nonempty (Menu l p) := ⟨⟨1,FiniteLaw.uniform,fun _ => v⟩⟩
  exact (upperValue_le d F q).trans (ciSup_le
    fun M => (abs_le.mp (game_bound d F hb hf q M)).2)

lemma upper_standard (d : ℝ≥0) (F : Table κ p) (L : ℕ) {c : ℝ}
    (h : ∀ q : Hierarchy (L+1), ∃ M : Menu L p, c ≤ game d F q M) :
    c ≤ upperValue d F L := by
  let _ : Nonempty (Hierarchy (L+1)) := ⟨zeroHierarchy _⟩
  apply le_ciInf
  intro q
  obtain ⟨M,hh⟩ := h q
  exact hh.trans (game_le d F q M)

theorem signed_upper (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (β : ℝ) :
    limsup (OAI.DilutedSpinGlass.pressure (OddLower.model (p+1) d β)) atTop ≤
      Real.log 2 + liminf (upperValue d (signedTable p β)) atTop := by
  let F := signedTable p β
  let π := OAI.DilutedSpinGlass.pressure (OddLower.model (p+1) d β)
  obtain ⟨B,hb,hf⟩ := finite_bound F
  have hc : IsBoundedUnder (· ≥ ·) atTop π := by
    refine ⟨Real.log 2 - B*d, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold π
    rw [signed_identity p d β hn,sub_eq_add_neg]
    exact add_le_add le_rfl (abs_le.mp (pressure_bound d F hb hf hn)).1
  rw [← sub_le_iff_le_add']
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le (upper_bounded d F).isCoboundedUnder_ge
  filter_upwards [poisson_upper hd F he] with l hl
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  apply limsup_le_of_le hc.isCoboundedUnder_le
  filter_upwards [hl,eventually_gt_atTop 0] with n hn hp
  have hu : poissonGraph d F n/n - ε ≤ upperValue d F l := by
    apply upper_standard
    intro q
    obtain ⟨M,hM⟩ := hn q
    exact ⟨M,sub_le_iff_le_add.mpr hM⟩
  unfold π
  rw [signed_identity p d β hp]
  unfold F at hu
  linarith

theorem cubic_upper {d : ℝ≥0} (hd : 0 < d) (β : ℝ) :
    limsup (OAI.DilutedSpinGlass.pressure (OddLower.model 3 d β)) atTop ≤
    Real.log 2 + liminf (upperValue d (signedTable 2 β)) atTop :=
  signed_upper 2 hd β

#print axioms signed_upper
#print axioms cubic_upper

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
