module
public import OddSpin.TapeExtension
public import OddSpin.CutCode

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Observing an arbitrary finite collection of cuts -/
open Set Moment
variable {n l : ℕ} {ms : List ℝ} {T U W : Shape} {σ : ℕ → ℕ} {f : Shape → ℝ} {C : ℝ}

def retain (n : ℕ) (ms : List ℝ) : Fiber (Tree.slot n) where
  Index := Key n ms
  code := tape n ms
  kept _ := true
  meas i := (tape_meas n ms) (measurableSet_singleton i)

def event (n : ℕ) (ms : List ℝ) (T : Shape) := {U | EqualAt n ms U T}

lemma retain_event (n : ℕ) (ms : List ℝ) (T : Shape) :
    (retain n ms).cell (tape n ms T) = event n ms T :=
  Set.ext fun _ => same_tape

lemma event_meas (n : ℕ) (ms : List ℝ) (T : Shape) :
    MeasurableSet (event n ms T) :=
  (retain_event n ms T) ▸ (retain n ms).cell_meas _

def reading (n : ℕ) (ms : List ℝ) (T U : Shape) := yes (EqualAt n ms U T)

lemma reading_reads (n : ℕ) (ms : List ℝ) (T : Shape) : Reads n ms (reading n ms T) :=
  fun _ _ he => congrArg yes (propext ⟨he.symm.trans,he.trans⟩)

def portion (n : ℕ) (ms : List ℝ) (T : Shape) := (Tree.law n).restrict (event n ms T)

instance (n : ℕ) (ms : List ℝ) (T : Shape) : IsFiniteMeasure (portion n ms T) :=
  inferInstanceAs (IsFiniteMeasure ((Tree.law n).restrict _))

def chance (n : ℕ) (ms : List ℝ) (T : Shape) := ∫ _ : Shape, (1:ℝ) ∂portion n ms T

def retainedAvg (n : ℕ) (ms : List ℝ) (f : Shape → ℝ) (T : Shape) :=
  (∫ U, f U ∂portion n ms T)/chance n ms T

lemma chance_eq (n : ℕ) (ms : List ℝ) (T : Shape) :
    chance n ms T = (Tree.law n).real (event n ms T) := by
  simp [chance,portion]

lemma observe_eq (n : ℕ) (ms : List ℝ) (f : Shape → ℝ) (T : Shape) :
    retainedAvg n ms f T = (retain n ms).project f T := by
  rw [retainedAvg,chance_eq,portion]
  have h : event n ms T = {U : Shape | tape n ms U = tape n ms T} :=
    Set.ext fun _ => same_tape.symm
  rw [h]
  rfl

lemma observe_bound (hf : ∀ T, |f T| ≤ 1) (n : ℕ) (ms : List ℝ) (T : Shape) :
    |retainedAvg n ms f T| ≤ 1 := by
  rw [observe_eq]
  exact (retain n ms).project_bound hf T

lemma observe_reads (n : ℕ) (ms : List ℝ) (f : Shape → ℝ) : Reads n ms (retainedAvg n ms f) := by
  intro T U he
  rw [observe_eq,observe_eq]
  exact congrArg ((retain n ms).val f) (same_tape.mpr he)

theorem observe_orthogonal (hf : Integrable f (Tree.law n)) (hb : ∀ U, |f U|≤1)
    {g : Shape → ℝ} (hg : Reads n ms g) :
    ∫ T, g T * (f T - retainedAvg n ms f T) ∂Tree.law n = 0 := by
  classical
  simp_rw [observe_eq]
  apply (retain n ms).normal hf hb
  refine ⟨fun i : Key n ms => if h : i ∈ Values n ms then g (decode ⟨i,h⟩) else 0,
    fun i hi => by contradiction,Eventually.of_forall fun T => ?_⟩
  change g T = if h : tape n ms T ∈ Values n ms then g (decode ⟨_,h⟩) else 0
  rw [dite_eq_left (show tape n ms T ∈ Values n ms from (ticket n ms T).property)]
  exact (hg.recover T).symm

lemma portion_integral (n : ℕ) (ms : List ℝ) (T : Shape) (f : Shape → ℝ) :
    ∫ U, f U ∂portion n ms T = ∫ U, f U * reading n ms T U ∂Tree.law n := by
  rw [portion,← integral_indicator (event_meas _ _ _),event,indicator_yes]
  rfl

lemma portion_ae (n : ℕ) (ms : List ℝ) (T : Shape) :
    ∀ᵐ U ∂portion n ms T, Good n U ∧ EqualAt n ms U T :=
  (ae_restrict_of_ae (good_ae n)).and (ae_restrict_mem (event_meas n ms T))


end
end OddSpin.Layer
