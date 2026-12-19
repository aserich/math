module
public import OddSpin.CutCode

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica


/-! # Compression to a single exponent, including the pair coordinate -/
open Moment OneStep

def degree (i : ℕ) := 2 * (i+1)

def view : (i : ℕ) → Shape → (axis forest i).Ω
  | 0 => fun T => T 0 1
  | _+1 => id

lemma view_law (i : ℕ) :
    MeasurePreserving (view i) (law (degree i)) (axis forest i).law := by
  cases i with
  | zero => exact two_paths
  | succ i => exact MeasurePreserving.id (law (degree (i+1)))

def raw (x : Box forest) (n : ℕ) (T : Shape) :=
  x (n/2-1) (view (n/2-1) T)

lemma raw_at (x : Box forest) (i : ℕ) :
    raw x (degree i) = fun T => x i (view i T) := by
  unfold raw
  rw [show degree i/2-1 = i by unfold degree; omega]

lemma raw_meas {x : Box forest} (hx : Cube x) (n : ℕ) : Measurable (raw x n) :=
  (hx.meas _).comp (view_law _).measurable

lemma raw_bd {x : Box forest} (hx : Cube x) (n : ℕ) (T : Shape) : |raw x n T| ≤ 1 :=
  hx.bd _ _

lemma raw_valid {x : Box forest} (hx : Cube x) : ValidFamily (raw x) :=
  fun n _ _ => ⟨raw_meas hx n,raw_bd hx n⟩

variable {n : ℕ} {m : ℝ} {x : Box forest} {z : Directing}

lemma pair_slice (hm : m ≤ 1) : MeasurePreserving (fun T => T 0 1)
    (slice 2 m (labels (0 : Labels 2))) (Replica.unit.restrict (Ioi m)) := by
  rw [Measure.restrict_congr_set (show Ioi m =ᵐ[Replica.unit] Ici m from
    ae_restrict_of_ae (Ioi_ae_eq_Ici (a:=m) (μ:=volume)))]
  have he : {T | Pattern 2 m (labels (0 : Labels 2)) T} =ᵐ[law 2]
      (fun T => T 0 1) ⁻¹' Ici m := by
    filter_upwards [valid_ae 2] with T hT
    change Pattern 2 m (labels (0 : Labels 2)) T ↔ m ≤ T 0 1
    refine ⟨fun h => (h 0 (by decide) 1 (by decide)).mpr rfl,fun h i hi j hj => ?_⟩
    simp only [labels,dite_eq_left hi,dite_eq_left hj,Pi.zero_apply,iff_true]
    interval_cases i <;> interval_cases j
    · exact hm.trans_eq (hT.refl (by decide)).symm
    · exact h
    · exact h.trans_eq (hT.comm _ _)
    · exact hm.trans_eq (hT.refl (by decide)).symm
  unfold slice
  rw [Measure.restrict_congr_set he]
  exact two_paths.restrict_preimage measurableSet_Ici

lemma pair_given (hm : m ≤ 1) (hx : Cube x) :
    (pairCut m).avg (pair x) (pairCell m) = given 2 m (labels (0 : Labels 2)) (raw x 2) := by
  have hp := pair_slice hm
  have hI : (∫ t, pair x t ∂Replica.unit.restrict (Ioi m)) =
      (∫ T, raw x 2 T ∂slice 2 m (labels (0 : Labels 2))) := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (hx.pair_meas.aestronglyMeasurable)]
    rfl
  have hm' : mass 2 m (labels (0 : Labels 2)) = Replica.unit.real (Ioi m) := by
    rw [mass,← show (∫ _ : ℝ, (1:ℝ) ∂Replica.unit.restrict (Ioi m)) =
      ∫ _ : Shape, (1:ℝ) ∂slice 2 m (labels (0 : Labels 2)) from by
        rw [← hp.map_eq,integral_map hp.measurable.aemeasurable aestronglyMeasurable_const]]
    simp
  unfold Fiber.avg Fiber.mass
  change (∫ t in {t : ℝ | decide (m < t) = true}, pair x t ∂Replica.unit) /
    Replica.unit.real {t : ℝ | decide (m < t) = true} = _
  simp only [decide_eq_true_eq,given,hm',← hI]
  rfl

lemma pair_mixed (z : Directing) :
    mixed (0 : Labels 2) z = block (generate z) 1 1 := by
  unfold mixed block
  apply integral_congr_ae
  filter_upwards with y
  rw [generate_mom,pow_one]
  have hw : width (0 : Labels 2) 0 = 2 := by decide
  have hv : width (0 : Labels 2) 1 = 0 := by decide
  rw [monomial,Fin.prod_univ_two,hw,hv,show scalar 0 y = 1 by simp [scalar],mul_one]

open Classical in
def symmetric (m : ℝ) (z : Directing) : Box forest
  | 0 => Replica.plateau m (block (generate z) 1 1)
  | i+1 => fun T =>
      let b := code (degree (i+1)) m T
      if evenBlocks b then mixed b z else 0

theorem compress (hm : m ∈ Ioo (0:ℝ) 1) (hx : Cube x) (h : Rows m (raw x)) :
    ∃ z : Directing, Same (proj (forestCut m) m x) (symmetric m z) := by
  obtain ⟨z,hz⟩ := projecting hm (raw_valid hx) h
  refine ⟨z,?_⟩
  intro i
  cases i with
  | zero =>
    have hp := pair_given hm.2.le hx
    rw [← hz 2 (by decide) (by decide),pair_mixed] at hp
    change (pairCut m).project (pair x) =ᵐ[Replica.unit] plateau m _
    refine Eventually.of_forall fun (t : ℝ) => ?_
    change (if decide (m < t) = true then (pairCut m).avg (pair x)
      (decide (m < t)) else 0) = _
    split_ifs with h₁
    · rw [h₁]; rw [plateau,ite_eq_left (of_decide_eq_true h₁)]; exact hp
    · simp [plateau,show ¬m<t from fun ht => h₁ (decide_eq_true ht)]
  | succ i =>
    change (cut (degree (i+1)) m).project (x (i+1)) =ᵐ[law (degree (i+1))] _
    filter_upwards [valid_ae _] with T hT
    have he := hz (degree (i+1)) (by unfold degree;omega) (even_two_mul _)
      (code (degree (i+1)) m T)
    rw [raw_at] at he
    apply (proj_at hm.2.le hT (hT.pattern hm.2.le) (fun T => x (i+1) (view (i+1) T))).trans
    unfold symmetric
    dsimp only
    rw [he]
    split <;> simp_all only


end
end OddSpin.Tree
