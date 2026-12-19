module
public import OddSpin.PhasePoint
public import OddSpin.PartOne

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # A real-valued hierarchy as a law of magnetizations

The first level of a trial is quenched (exponent zero), its last level is
a spin (exponent one). Only the intermediate levels encode the field.
Zero atoms in the finite-game presentation can be discarded. -/
variable {α X Y : Type} [Fintype α] {L k : ℕ}

lemma realizeLaw (P : FiniteLaw α) (v : α → X) :
    ∃ Q : Law X, ∀ f, Q.avg f = P.expect fun a => f (v a) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨Q,h⟩ := encode_simple (P.asProbability id).toMeasure (SimpleFunc.ofFinite v)
  exact ⟨Q,fun f => (h f).trans (P.integral_asProbability id fun x => f (v x))⟩

def lawOf (P : FiniteLaw α) (v : α → X) := (realizeLaw P v).choose.canon

lemma lawOf_avg (P : FiniteLaw α) (v : α → X) (f : X → ℝ) :
    (lawOf P v).avg f = P.expect fun a => f (v a) := by
  rw [lawOf,Law.canon_avg]; exact (realizeLaw P v).choose_spec f

lemma map_lawOf (P : FiniteLaw α) (v : α → X) (f : X → Y) :
    (lawOf P v).map f = lawOf P (f ∘ v) := by
  refine Law.eq (μ:=_) (ν:=lawOf P (f ∘ v)) (Law.canon_map ..) (Law.canon_canon _) ?_
  intro g
  rw [Law.map_avg,lawOf_avg,lawOf_avg]; rfl

def extract [MeasurableSpace X] (q : ProbabilityMeasure X) (f : X → Y) (y : Y) : Law Y := by
  classical
  exact if h : ∃ ν : Law Y, ∀ g, ν.avg g = ∫ x, g (f x) ∂q.toMeasure then h.choose.canon
    else Law.point y

lemma extract_pm [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : FiniteLaw α) (v : α → X) (f : X → Y) (y : Y) :
    extract (P.asProbability v) f y = lawOf P (fun a => f (v a)) := by
  have he (g : Y → ℝ) : (lawOf P (fun a => f (v a))).avg g =
      ∫ x, g (f x) ∂(P.asProbability v).toMeasure := by
    rw [lawOf_avg, FiniteLaw.integral_asProbability]
  have h : ∃ ν : Law Y, ∀ g, ν.avg g = ∫ x, g (f x) ∂(P.asProbability v).toMeasure := ⟨_,he⟩
  rw [extract,dite_eq_left h]
  exact Law.eq (Law.canon_canon _) (Law.canon_canon _) fun g =>
    (Law.canon_avg _ g).trans ((h.choose_spec g).trans (he g).symm)

def levels : {l : ℕ} → (Fin l → ℝ) → List ℝ
  | 0,_ => []
  | _+1,m => m 0 :: levels (fun i => m i.succ)

def fieldMark : {l : ℕ} → (m : Fin l → ℝ) → Hierarchy l → Layer.Trial (levels m)
  | 0,_,x => polarized (Real.tanh x)
  | l+1,m,x => node (m 0) (extract (X:=Hierarchy l) x
      (fieldMark (fun i => m i.succ)) (constantSpin _ 0))

lemma fieldMark_pm (m : Fin (L+1) → ℝ) (P : FiniteLaw α) (f : α → Hierarchy L) :
    fieldMark m (P.asProbability f) =
    node (m 0) (lawOf P (fun a => fieldMark (fun i => m i.succ) (f a))) := by
  change node (m 0) (extract (X:=Hierarchy L) (P.asProbability f)
    (fieldMark (fun i => m i.succ)) (constantSpin _ 0)) = _
  rw [extract_pm]



lemma levels_eq (m : Fin L → ℝ) : levels m = List.ofFn m := by
  induction L with
  | zero => simp [levels]
  | succ l ih => rw [levels,List.ofFn_succ,ih]

lemma levels_ordered (m : Fin L → ℝ) (hp : ∀ i, 0 < m i) (hm : Monotone m)
    (hu : ∀ i, m i ≤ 1) : ordered (levels m) := by
  induction L with
  | zero => exact trivial
  | succ l ih =>
    refine ⟨hp 0,?_,ih _ (fun i => hp i.succ)
      (fun i j h => hm (show i.succ ≤ j.succ from Nat.succ_le_succ h)) (fun i => hu i.succ)⟩
    cases l with
    | zero => exact hu _
    | succ l => exact hm (Fin.zero_le (0 : Fin (l+1)).succ)

abbrev grid (L : ℕ) := levels (gridM L)

lemma grid_ordered (L : ℕ) : ordered (grid L) :=
  levels_ordered _ (gridM_pos L) (fun _ _ h => gridExponents_mono L (Fin.castSucc_le_castSucc_iff.mpr h))
    fun i => (gridExponents_mono L (Fin.le_last i.castSucc)).trans_eq (gridExponents_last L)

def roots (T : Stationary.Trial L) : Mark (grid L) :=
  node 0 (lawOf T.law (fun a => fieldMark (gridM L) (T.mark a)))

def row (T : Stationary.Trial L) : Record := ⟨_,grid_ordered _,roots T⟩

variable {αs : Fin k → Type} [∀ i,Fintype (αs i)]

def children {l : ℕ} (U : (i : Fin k) → KernelTower (αs i) (l+1)) :=
  FiniteLaw.pi (fun i => (U i).1)

def knobs {l : ℕ} (U : (i : Fin k) → KernelTower (αs i) (l+1)) (b : ∀ i, αs i) :=
  fun i => (U i).2 (b i)

def nextD {l : ℕ} (D : (i : Fin k) → FinitePath (αs i) (l+1) → ℝ) (b : ∀ i, αs i) :=
  fun i (y : FinitePath (αs i) l) => D i (b i,y)

def partner : {l : ℕ} → (m : Fin l → ℝ) → ((i : Fin k) → KernelTower (αs i) l) →
    ((i : Fin k) → FinitePath (αs i) l → ℝ) → Layer.Trial (levels m)
  | 0,_,_,D => polarized (∏ i, Real.tanh (D i ()))
  | _+1,m,U,D => node (m 0) (lawOf (children U)
      (fun b => partner (fun i => m i.succ) (knobs U b) (nextD D b)))

def ticket (v : control L k) : Layer.Trial (grid L) :=
  partner (gridM L) (present v).U (present v).D

def route (M : Menu L k) : Mark (grid L) :=
  node 0 (lawOf M.law (fun a => ticket (M.v a)))

def path (M : Menu L k) : Record := ⟨_,grid_ordered _,route M⟩

end
end OddSpin.Link
