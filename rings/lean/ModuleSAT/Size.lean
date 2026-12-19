module
public import ModuleSAT.Isolate

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {G F : Type*} [AddCommGroup G] [AddCommGroup F]

/-- The number of nats in a uniform subgroup element. -/
def hsize (L : AddSubgroup G) : ℝ := log (Nat.card L)

def cost (U C : AddSubgroup G) := hsize U - hsize (U ⊓ C)

variable [Finite G]

theorem hsize_nonneg (U : AddSubgroup G) : 0 ≤ hsize U := by
  apply Real.log_nonneg
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne' : 1 ≤ Nat.card U)

theorem hsize_mono {U V : AddSubgroup G} (h : U ≤ V) : hsize U ≤ hsize V := by
  apply Real.log_le_log
  · exact_mod_cast (Nat.card_pos : 0 < Nat.card U)
  · exact_mod_cast Nat.le_of_dvd (Nat.card_pos : 0 < Nat.card V)
      (AddSubgroup.card_dvd_of_le h)

theorem rel_pos (C U : AddSubgroup G) : 0 < C.relIndex U := by
  have h : C.relIndex U * Nat.card ↥(C ⊓ U) ≠ 0 := by
    rw [C.relIndex_mul_card]
    exact Nat.card_pos.ne'
  exact Nat.pos_of_ne_zero (left_ne_zero_of_mul h)

theorem index_cost (C U : AddSubgroup G) :
    log (C.relIndex U : ℝ) = cost U C := by
  have hi : 0 < C.relIndex U := rel_pos C U
  have hj := C.relIndex_mul_card U
  have hp := Nat.card_pos (α := ↥(C ⊓ U))
  have hl := congrArg (fun n : ℕ => log n) hj
  simp only [Nat.cast_mul] at hl
  rw [log_mul (by positivity) (by positivity)] at hl
  unfold cost hsize
  rw [inf_comm U]
  exact eq_sub_of_add_eq hl

theorem cost_ge {C U : AddSubgroup G} (h : ¬ U ≤ C) :
    log 2 ≤ cost U C := by
  have h1 : C.relIndex U ≠ 1 := mt AddSubgroup.relIndex_eq_one.mp h
  have h0 : 0 < C.relIndex U := rel_pos C U
  rw [← index_cost]
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (show 2 ≤ C.relIndex U by omega)

theorem cost_nonneg (C U : AddSubgroup G) : 0 ≤ cost U C :=
  sub_nonneg.mpr (hsize_mono inf_le_left)

theorem sup_cost (U V : AddSubgroup G) : hsize (U ⊔ V) - hsize V = cost U V := by
  have h := congrArg (fun n : ℕ => log n) (AddSubgroup.relIndex_sup_right U V)
  rw [index_cost, index_cost] at h
  simpa only [cost, inf_eq_right.mpr (show V ≤ U ⊔ V from le_sup_right)] using h

theorem modular (U V : AddSubgroup G) :
    hsize (U ⊔ V) + hsize (U ⊓ V) = hsize U + hsize V := by
  have h := sup_cost U V
  unfold cost at h
  linarith

/-- Mixed difference in two enlargements, with any fixed background W. -/
theorem size_submodular {U U' V V' : AddSubgroup G}
    (hu : U ≤ U') (hv : V ≤ V') (W : AddSubgroup G) :
    hsize (W ⊔ U' ⊔ V') + hsize (W ⊔ U ⊔ V) ≤
      hsize (W ⊔ U' ⊔ V) + hsize (W ⊔ U ⊔ V') := by
  let A := W ⊔ U' ⊔ V
  let B := W ⊔ U ⊔ V'
  have hl : W ⊔ U ⊔ V ≤ A ⊓ B :=
    le_inf (sup_le_sup (sup_le_sup le_rfl hu) le_rfl)
      (sup_le_sup le_rfl hv)
  have hr : W ⊔ U' ⊔ V' ≤ A ⊔ B :=
    sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_right)
  exact (add_le_add (hsize_mono hr) (hsize_mono hl)).trans_eq (modular A B)

theorem cost_mono {U V : AddSubgroup G} (hu : U ≤ V) (C : AddSubgroup G) :
    cost U C ≤ cost V C := by
  rw [← sup_cost, ← sup_cost]
  exact sub_le_sub (hsize_mono (sup_le_sup hu le_rfl)) le_rfl

variable [Finite F]
theorem slice_cost (U : AddSubgroup G) (a : G →+ F) (C : AddSubgroup F) :
    hsize (U.map a ⊔ C) - hsize C = cost U (C.comap a) := by
  rw [sup_cost, ← index_cost, ← index_cost, AddSubgroup.relIndex_comap]

omit [Finite F] in
theorem image_cost (U : AddSubgroup G) (a : G →+ F) :
    hsize (U.map a) = cost U a.ker := by
  rw [← index_cost, AddSubgroup.relIndex_ker]
  rfl

end
end ModuleSAT

