module
public import Bethe.Clip

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {F : T.Decision} {U : ℕ → T.Decision} {L : ℝ}

/-- The neutral choice for any omitted edge. -/
def neutral (w : ℝ) := w/(1+w)

theorem neutral_unit {w : ℝ} (hw : 0 ≤ w) : UnitProb (neutral w) :=
  ⟨div_nonneg hw (by positivity), (div_le_one (by positivity : 0 < 1+w)).mpr (by linarith)⟩

theorem neutral_pay {w : ℝ} (hw : 0 ≤ w) : reward w (neutral w) = 0 := by
  rcases hw.eq_or_lt with he|hp
  · simp [← he,neutral]
  have h₁ : 1-neutral w = 1/(1+w) := by unfold neutral;field_simp;ring
  have h₂ : log (neutral w) = log w - log (1+w) := log_div hp.ne' (by positivity)
  have h₃ : log (1-neutral w) = -log (1+w) := by rw [h₁,one_div,log_inv]
  unfold reward h negMulLog
  rw [h₂,h₃]
  ring

namespace Tree

theorem Question.keep_seen {u v : T.Question r} (h : u.see D = v.see D) (d : ℕ) :
    T.keep d u.x.1 u.i ↔ T.keep d v.x.1 v.i := by
  rcases (Ink.face_iff.mp h).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact and_congr (Iff.of_eq (congrArg (· ≤ d) (Ink.base h₁).2)) (Iff.of_eq (congrArg (· ≤ d) (Ink.base h₂).2))
  exact (and_congr (Iff.of_eq (congrArg (· ≤ d) (Ink.base h₁).2)) (Iff.of_eq (congrArg (· ≤ d) (Ink.base h₂).2))).trans and_comm

theorem Question.keep_meas (T : Tree) (r d : ℕ) :
    MeasurableSet {u : T.Question r | T.keep d u.x.1 u.i} :=
  Question.event ⟨Scope.plain Paint.blank,fun _ _ h => Question.keep_seen h d⟩

theorem Question.neutral_meas (T : Tree) (r : ℕ) :
    Measurable (fun u : T.Question r => neutral u.weight) :=
  (Question.mweight _ _).div (measurable_const.add (Question.mweight _ _))

theorem seeded_keep (T : Tree) (d i : ℕ) :
    MeasurableSet {x : T.V × Ω | T.keep d x.1 i} := measurable_fst (T.keep_m d i)

theorem seeded_neutral (T : Tree) (i : ℕ) :
    Measurable (fun x : T.V × Ω => neutral (T.w x.1 i)) :=
  ((T.mw i).comp measurable_fst).div (measurable_const.add ((T.mw i).comp measurable_fst))

namespace Decision

def shield (F : T.Decision) (d : ℕ) : T.Decision where
  p x i := if T.keep d x.1 i then F.p x i else neutral (T.w x.1 i)
  unit x i := by split; exact F.unit _ _;exact neutral_unit (T.hw _ _)
  zero x i he := by rw [F.zero _ _ he,he];simp [neutral]
  meas i := Measurable.ite (T.seeded_keep d i) (F.meas i) (T.seeded_neutral i)
  symm x i hi := by
    have hh : T.keep d (T.hop x i).1 (T.back x.1 i) ↔ T.keep d x.1 i :=
      (T.keep_rev d x.1 i hi).symm
    have hw : T.w (T.hop x i).1 (T.back x.1 i) = T.w x.1 i := T.same _ _ hi
    simp only [hh,hw,F.symm x i hi]

theorem Reads.shield (h : F.Reads r) (d : ℕ) : (F.shield d).Reads r := by
  obtain ⟨g,hg,hu,he⟩ := h
  refine ⟨fun u => if T.keep d u.x.1 u.i then g u else neutral u.weight,
    Measurable.ite (Question.keep_meas _ _ _) hg (Question.neutral_meas _ _),?_,?_⟩
  · intro u;dsimp only;split;exact hu _;exact neutral_unit (T.hw _ _)
  intro u hv
  dsimp only
  rw [he u hv]
  rfl

theorem shield_pay (F : T.Decision) (d : ℕ) (x : T.V × Ω) (i : ℕ) :
    (F.shield d).pay x i = if T.keep d x.1 i then F.pay x i else 0 := by
  simp only [Decision.pay,shield]
  split
  · rfl
  exact neutral_pay (T.hw _ _)

theorem shield_star (F : T.Decision) (d : ℕ) (x : T.V × Ω) :
    T.seeds.star (F.shield d).pay x = (T.cut d).seeds.star F.pay x := by
  change (∑ i ∈ T.ports x.1, _) = ∑ i ∈ (T.ports x.1).filter (T.keep d x.1), _
  simp only [sum_filter,shield_pay]

theorem shield_bound (hW : T.Bounded W) (d : ℕ) (_ha : 0 < a)
    (h : ∀ x, ∀ i ∈ T.ports x.1, |F.pay x i| ≤ edgeBound W a) :
    (F.shield d).BoundPay (d*edgeBound W a) := by
  intro x
  erw [shield_star]
  refine ((T.cut d).seeds.star_bound (f:=F.pay) (v:=x)
    (fun i hi => h x i (T.cut_sub d x.1 hi))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (T.cut_cap d x.1)) (edgeBound_nn hW.1 _)

end Decision
end Tree
end
end Bethe
