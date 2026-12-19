module
public import OddSpin.NameLift
public import OddSpin.Profiles

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica


/-! # The one-step orthogonal projector on actual trees -/

variable {T U : Shape} {m : ℝ} {n : ℕ} {b : Names}

def indicator (n : ℕ) (m : ℝ) (T : Shape) : Fin n → Fin n → Bool :=
  fun i j => decide (m ≤ T i j)

lemma ind_meas (n : ℕ) (m : ℝ) : Measurable (indicator n m) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  change Measurable fun T : Shape => decide (m ≤ T i j)
  have hu : MeasurableSet {T : Shape | m ≤ T i j} :=
    measurableSet_le measurable_const (by fun_prop)
  apply measurable_to_countable'
  intro a
  cases a
  · change MeasurableSet {T : Shape | decide (m ≤ T i j) = false}
    simp only [decide_eq_false_iff_not]; exact hu.compl
  · change MeasurableSet {T : Shape | decide (m ≤ T i j) = true}
    simpa only [decide_eq_true_eq] using hu

def tag {n : ℕ} (a : Fin n → Fin n → Bool) (i : Fin n) :=
  if h : ∃ j, a i j = true then Classical.choose h else i

def code (n : ℕ) (m : ℝ) (T : Shape) : Labels n := tag (indicator n m T)

lemma code_meas (n : ℕ) (m : ℝ) : Measurable (code n m) :=
  (measurable_of_finite tag).comp (ind_meas n m)

lemma Valid.eqtag (h : Valid n T) (hm : m ≤ 1) (i : Fin n) :
    m ≤ T i (code n m T i) := by
  let H : ∃ j, indicator n m T i j = true :=
    ⟨i,decide_eq_true (hm.trans_eq (h.refl i.isLt).symm)⟩
  rw [code,tag,dite_eq_left H]
  exact of_decide_eq_true (Classical.choose_spec H)

lemma Valid.tag_same (h : Valid n T) (i j : Fin n) (he : m ≤ T i j) :
    code n m T i = code n m T j := by
  have hh : indicator n m T i = indicator n m T j := by
    funext k
    have h₀ : m ≤ T i k ↔ m ≤ T j k := ⟨h.lift (he.trans_eq (h.comm i j)),h.lift he⟩
    simp only [indicator,h₀]
  have hu : ∃ k, indicator n m T i k = true := ⟨j,decide_eq_true he⟩
  unfold code tag
  simp only [← hh,dite_eq_left hu]

lemma Valid.pattern (h : Valid n T) (hm : m ≤ 1) :
    Pattern n m (labels (code n m T)) T := by
  intro i hi j hj
  simp only [labels,dite_eq_left hi,dite_eq_left hj,Fin.val_inj]
  refine ⟨h.tag_same ⟨i,hi⟩ ⟨j,hj⟩,fun he => ?_⟩
  have h' := h.eqtag hm ⟨i,hi⟩
  rw [he] at h'
  exact h.lift h' ((h.eqtag hm ⟨j,hj⟩).trans_eq (h.comm _ _))

lemma codes_eq (hT : Pattern n m b T) (hU : Pattern n m b U) :
    code n m T = code n m U := by
  apply congrArg tag
  funext i j
  simp [indicator,hT _ i.isLt _ j.isLt,hU _ i.isLt _ j.isLt]

open Moment

def slot (n : ℕ) : Slot := ⟨Shape,law n⟩
def forest : Space := fun i => slot (2*(i+2))
def evenBlocks (b : Labels n) : Prop := ∀ i, Even (width b i)

open Classical in
def cut (n : ℕ) (m : ℝ) : Fiber (slot n) where
  Index := Labels n
  code := code n m
  kept b := decide (evenBlocks b)
  meas i := (code_meas n m) (measurableSet_singleton i)

def forestCut (m : ℝ) : Branches forest := fun i => cut (2*(i+2)) m

lemma cell_eq (hm : m ≤ 1) (hV : Valid n T) (h : Pattern n m b T) :
    (cut n m).cell (code n m T) =ᵐ[law n] {U | Pattern n m b U} := by
  filter_upwards [valid_ae n] with U hU
  change (code n m U = code n m T) ↔ Pattern n m b U
  refine ⟨fun he => ?_,fun hu => codes_eq hu h⟩
  have hp := hU.pattern hm
  rw [he] at hp
  intro i hi j hj
  rw [hp _ hi _ hj]
  have h₁ := hV.pattern hm
  rw [← h₁ _ hi _ hj,h _ hi _ hj]

open Classical in
lemma proj_at (hm : m ≤ 1) (hT : Valid n T) (h : Pattern n m b T)
    (f : Shape → ℝ) :
    (cut n m).project f T = if _ : evenBlocks (code n m T) then given n m b f else 0 := by
  have he := cell_eq hm hT h
  unfold Fiber.project Fiber.val Fiber.avg Fiber.mass given
  rw [mass_eq]
  rw [show (cut n m).code T = code n m T from rfl]
  change (if (cut n m).kept (code n m T) then
    (∫ t in (cut n m).cell (code n m T), f t ∂law n) /
    (law n).real ((cut n m).cell (code n m T)) else 0) = _
  rw [Measure.restrict_congr_set he]
  simp only [Measure.real]
  rw [measure_congr he]
  simp [cut,slice]


end
end OddSpin.Tree
