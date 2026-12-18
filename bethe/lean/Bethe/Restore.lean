module
public import Bethe.ComponentAvg

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable (F : (T.cut d).Decision)

def Question.project (d : ℕ) (u : T.Question (r+1)) : (T.cut d).Question r := ⟨u.x,u.i⟩

theorem Question.project_meas (T : Tree) (d r : ℕ) :
    Measurable (Question.project (T:=T) (r:=r) d) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  apply MeasurableSpace.generateFrom_le
  rintro s ⟨D,h⟩
  exact Question.event (T:=T) (r:=r+1) (s:=Question.project d ⁻¹' s)
    ⟨D,fun u v he => h (u.project d) (v.project d) (D.view_cut d he)⟩

namespace Decision
/-- Put back a deleted edge with its independent bond probability. -/
def restore : T.Decision where
  p x i := if T.keep d x.1 i then F.p x i else neutral (T.w x.1 i)
  unit x i := by split;exact F.unit _ _;exact neutral_unit (T.hw _ _)
  zero x i he := by rw [F.zero _ _ he,he];simp [neutral]
  meas i := Measurable.ite (T.seeded_keep d i) (F.meas i) (T.seeded_neutral i)
  symm x i hi := by
    have hh : T.keep d (T.hop x i).1 (T.back x.1 i) ↔ T.keep d x.1 i :=
      (T.keep_rev d x.1 i hi).symm
    have hw : T.w (T.hop x i).1 (T.back x.1 i) = T.w x.1 i := T.same _ _ hi
    simp only [hh,hw]
    split
    next ht => exact F.symm x i (T.mem_cut.mpr ⟨hi,ht⟩)
    rfl

theorem restore_reads (h : F.Reads r) : F.restore.Reads (r+1) := by
  obtain ⟨g,hg,hu,he⟩ := h
  refine ⟨fun u => if T.keep d u.x.1 u.i then g (u.project d) else neutral u.weight,
    Measurable.ite (Question.keep_meas _ _ _) (hg.comp (Question.project_meas T d r))
      (Question.neutral_meas _ _),?_,?_⟩
  · intro u;dsimp only;split;exact hu _;exact neutral_unit (T.hw _ _)
  intro u hv
  dsimp only [restore]
  split
  next ht => exact he _ (T.mem_cut.mpr ⟨hv,ht⟩)
  rfl

theorem restore_pay (x : T.V × Ω) (i : ℕ) :
    F.restore.pay x i = if T.keep d x.1 i then F.pay x i else 0 := by
  dsimp only [pay,restore]
  split
  · rfl
  exact neutral_pay (T.hw _ _)

theorem restore_star (x : T.V × Ω) : T.seeds.star F.restore.pay x =
    (T.cut d).seeds.star F.pay x := by
  change (∑ i ∈ T.ports x.1, _) = ∑ i ∈ (T.ports x.1).filter (T.keep d x.1), _
  simp only [sum_filter,restore_pay]

theorem restore_finite (hf : F.finiteScore) : F.restore.finiteScore := by
  unfold finiteScore
  erw [funext F.restore_star]
  exact hf

theorem kept_restore {x : T.V × Ω} (hi : i ∈ T.ports x.1) (h : ¬T.hit d x.1) :
    i ∈ F.restore.opened.ports x ↔ i ∈ F.opened.ports x := by
  have he : (T.cut d).ports x.1 = T.ports x.1 := not_not.mp h
  have ht : T.keep d x.1 i := (T.mem_cut.mp (show i ∈ (T.cut d).ports x.1 by rw [he];exact hi)).2
  erw [F.restore.mem,F.mem,he]
  simp only [kept,restore,ite_eq_left ht]
  rfl

theorem restore_ports {x : T.V × Ω} (h : ¬T.hit d x.1) :
    F.restore.opened.ports x = F.opened.ports x := by
  ext i
  by_cases hi : i ∈ T.ports x.1
  · exact F.kept_restore hi h
  exact iff_of_false (fun he => hi (F.restore.mem.mp he).1)
    (fun he => hi (T.cut_sub _ _ (F.mem.mp he).1))

def touched (T : Tree) (d : ℕ) (x : T.V × Ω) := ENNReal.ofReal (T.cost d x.1)

theorem touched_bound (T : Tree) (d : ℕ) (x : T.V × Ω) : touched T d x ≤ 1 := by
  unfold touched cost
  split <;> simp

theorem mtouched (T : Tree) (d : ℕ) : Measurable (touched T d) :=
  ((T.cost_m d).comp measurable_fst).ennreal_ofReal

theorem touched_sum (T : Tree) (d : ℕ) :
    (∫ x, (touched T d x).toReal ∂T.seeds.μ) = T.affected d := by
  have he (x : T.V × Ω) : (touched T d x).toReal = T.cost d x.1 := by
    unfold touched cost;split <;> simp
  change (∫ x, (touched T d x).toReal ∂T.μ.prod law) = _
  rw [funext he,integral_fun_fst,probReal_univ,one_smul]
  rfl

end Decision
end
end Bethe.Tree
