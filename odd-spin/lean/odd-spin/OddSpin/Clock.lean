module
public import OddSpin.TimeShift

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Clock
noncomputable section
open Replica

/-! # A bounded time change and its Jacobian -/

structure Warp where
  s : ℝ ≃o ℝ
  left : ∀ t ≤ 0, s t = t
  right : ∀ t ≥ 1, s t = t
  K : NNReal
  ge : 1 ≤ K
  lip : LipschitzWith K s
  inv : LipschitzWith K s.symm

def Warp.flip (W : Warp) : Warp :=
  ⟨W.s.symm,(fun t h => W.s.symm_apply_eq.mpr (W.left t h).symm),
   (fun t h => W.s.symm_apply_eq.mpr (W.right t h).symm),W.K,W.ge,W.inv,W.lip⟩

def Warp.small (W : Warp) (r : ℝ) := ∀ t, |W.s t - t| ≤ r

lemma Warp.small.flip {W : Warp} {r : ℝ} (h : W.small r) : W.flip.small r := by
  intro t
  simpa only [Warp.flip,W.s.apply_symm_apply,abs_sub_comm t] using h (W.s.symm t)

lemma Warp.small.nn {W : Warp} {r : ℝ} (h : W.small r) : 0 ≤ r :=
  (abs_nonneg _).trans (h 0)

variable (E : Set ℝ) {h : ℝ}

def move (E : Set ℝ) (h : ℝ) : Warp := by
  by_cases hh : h ∈ Ioo (0:ℝ) (1/2)
  · let s := (shift_mono E hh).orderIsoOfSurjective _ (onto E hh)
    refine ⟨s,fun _ h' => shift_lo E h',fun _ h' => shift_hi E h',2,by norm_num,shift_lip E hh,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro t u
    have hi : dist (s.symm t) (s.symm u)/2 ≤ dist (s (s.symm t)) (s (s.symm u)) :=
      (shift_dist E hh _ _).1
    rw [s.apply_symm_apply,s.apply_symm_apply] at hi
    norm_num; linarith
  · exact ⟨OrderIso.refl _,fun _ _ => rfl,fun _ _ => rfl,2,by norm_num,
      LipschitzWith.of_dist_le_mul fun t s => by simp; linarith [dist_nonneg (x:=t) (y:=s)],
      LipschitzWith.of_dist_le_mul fun t s => by simp; linarith [dist_nonneg (x:=t) (y:=s)]⟩

lemma move_eq (hh : h ∈ Ioo (0:ℝ) (1/2)) : ⇑(move E h).s = shift E h := by
  simp only [move,dite_eq_left hh]; rfl

lemma small (hh : h ∈ Ioo (0:ℝ) (1/2)) : (move E h).small (h*mass E) := by
  rw [Warp.small,move_eq E hh]
  exact shift_bound E hh.1.le

lemma mass_shift (hh : h ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    unit.real (Iic ((move E h).s t)) + h*seen E t = (1+h*mass E)*unit.real (Iic t) := by
  rw [← seen_all,← seen_all]
  rcases le_or_gt t 0 with h₁|h₁
  · simp [(move E h).left t h₁,seen_lo _ h₁]
  rcases le_or_gt 1 t with h₂|h₂
  · have hu : mass univ = 1 := probReal_univ
    rw [(move E h).right t h₂,seen_hi _ h₂,seen_hi _ h₂,hu]
    ring
  have hm := (move E h).s.monotone
  have ht : (move E h).s t ∈ Icc (0:ℝ) 1 := by
    simpa only [mem_Icc,(move E h).left 0 le_rfl,(move E h).right 1 le_rfl] using
      And.intro (hm h₁.le) (hm h₂.le)
  rw [seen_mid ht,move_eq E hh,shift,drift,seen_mid ⟨h₁.le,h₂.le⟩]
  ring

theorem balance (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    unit.map (move E h).s.symm + ENNReal.ofReal h • unit.restrict E =
      ENNReal.ofReal (1+h*mass E) • unit := by
  have h₁ := hh.1
  have h₂ := mass_nn E
  have hm : Measurable (move E h).s.symm := (move E h).inv.continuous.measurable
  have : IsFiniteMeasure (ENNReal.ofReal h • unit.restrict E) :=
    ⟨by rw [smul_apply,smul_eq_mul]; finiteness⟩
  apply Measure.ext_of_Iic
  intro t
  rw [add_apply,Measure.map_apply hm measurableSet_Iic,
    show (move E h).s.symm ⁻¹' Iic t = Iic ((move E h).s t) from
      Set.ext fun _ => (move E h).s.symm_apply_le,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₁.le,ENNReal.toReal_ofReal (by positivity)]
  exact mass_shift E hh t

def bias (E : Set ℝ) (g : ℝ → ℝ) := mass E * (∫ t, g t ∂unit) - ∫ t in E, g t ∂unit

theorem change (hh : h ∈ Ioo (0:ℝ) (1/2)) {g : ℝ → ℝ}
    (hm : Measurable g) (hg : Integrable g unit) :
    (∫ t, g ((move E h).s.symm t) ∂unit) = (∫ t, g t ∂unit) + h*bias E g := by
  have h₁ := hh.1
  have h₂ := mass_nn E
  have hi : Integrable g (unit.map (move E h).s.symm + ENNReal.ofReal h • unit.restrict E) := by
    rw [balance E hh]
    exact hg.smul_measure (by finiteness)
  have he := congrArg (fun ν => ∫ t, g t ∂ν) (balance E hh)
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_map (move E h).inv.continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal h₁.le,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,smul_eq_mul] at he
  unfold bias
  linarith

end
end OddSpin.Clock

