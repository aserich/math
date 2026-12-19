module
public import ModuleSAT.Law

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

abbrev Law (G : Type) [AddCommGroup G] [Finite G] := Dist (AddSubgroup G)
abbrev Rate (G : Type) [AddCommGroup G] := AddSubgroup G → ℝ
abbrev Mark (G F : Type) [AddCommGroup G] [AddCommGroup F] (k : ℕ) := Fin k → G →+ F
abbrev Marks (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F] (k : ℕ) :=
  Dist (Mark G F k)

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

def reach (a : Mark G F k) (U : Fin k → AddSubgroup G) :=
  ⨆ j, (U j).map (a j)

def omitAt (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :=
  reach a (Function.update U i ⊥)

def msg (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :=
  (omitAt a U i).comap (a i)

omit [Finite G] [Finite F] in
theorem reach_mono (a : Mark G F k) (h : U ≤ U') :
    reach a U ≤ reach a U' :=
  iSup_mono fun j => AddSubgroup.map_mono (h j)

omit [Finite G] [Finite F] in
theorem omit_mono (a : Mark G F k) (h : U ≤ U') (i : Fin k) :
    omitAt a U i ≤ omitAt a U' i :=
  reach_mono _ fun j => by
    by_cases hj : j = i
    · simp [hj]
    simp only [Function.update_of_ne hj]
    exact h _

omit [Finite G] [Finite F] in
theorem msg_mono (a : Mark G F k) (h : U ≤ U') (i : Fin k) :
    msg a U i ≤ msg a U' i :=
  fun _ hx => omit_mono a h i hx

omit [Finite G] [Finite F] in
theorem omit_le (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :
    omitAt a U i ≤ reach a U :=
  reach_mono _ fun j => by by_cases hj : j = i <;> simp [hj]

omit [Finite G] [Finite F] in
theorem reach_split (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :
    reach a U = (U i).map (a i) ⊔ omitAt a U i := by
  apply le_antisymm _ (sup_le (le_iSup _ i) (omit_le a U i))
  refine iSup_le fun j => ?_
  by_cases hj : j = i
  · rw [hj]; exact le_sup_left
  refine le_trans ?_ le_sup_right
  unfold omitAt reach
  refine le_trans ?_ (le_iSup _ j)
  simp [hj]

theorem reach_cost (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :
    hsize (reach a U) - hsize (omitAt a U i) = cost (U i) (msg a U i) := by
  rw [reach_split a U i,slice_cost]
  rfl

theorem reach_update (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k)
    (C : AddSubgroup G) :
    hsize (reach a (Function.update U i C)) = hsize (omitAt a U i) + cost C (msg a U i) := by
  have h := reach_cost a (Function.update U i C) i
  simp only [Function.update_self,msg,omitAt,Function.update_idem] at h
  exact sub_eq_iff_eq_add'.mp h

theorem hsize_gap (h : S < T) : log 2 ≤ hsize T - hsize S := by
  have h' := cost_ge (not_le_of_gt h)
  rwa [cost,inf_eq_right.mpr h.le] at h'

omit [Finite G] in
@[simp] theorem hsize_bot : hsize (⊥ : AddSubgroup G) = 0 := by
  simp [hsize]

omit [Finite G] in
theorem hsize_top : hsize (⊤ : AddSubgroup G) = log (Nat.card G) := by simp [hsize]

theorem cost_le (S T : AddSubgroup G) : cost S T ≤ log (Nat.card G) := by
  rw [← hsize_top]
  exact (sub_le_self _ (hsize_nonneg _)).trans (hsize_mono le_top)

omit [Finite G] in
@[simp] theorem cost_bot (S : AddSubgroup G) : cost S ⊥ = hsize S := by simp [cost]
omit [Finite G] in
@[simp] theorem cost_top (S : AddSubgroup G) : cost S ⊤ = 0 := by simp [cost]

theorem cost_anti (S : AddSubgroup G) (h : C ≤ T) : cost S T ≤ cost S C :=
  sub_le_sub le_rfl (hsize_mono (inf_le_inf le_rfl h))

theorem cost_diff (h : S ≤ T) : cost T C - cost S C ≤ hsize T - hsize S :=
  by unfold cost; linarith [hsize_mono (inf_le_inf h (le_refl C))]

theorem cost_submodular (h : S ≤ T) {C C' : AddSubgroup G} (h' : C ≤ C') :
    cost T C' - cost T C ≤ cost S C' - cost S C := by
  have e := size_submodular h h' ⊥
  simp only [bot_sup_eq] at e
  rw [← sup_cost, ← sup_cost, ← sup_cost, ← sup_cost]
  linarith

end
end ModuleSAT

