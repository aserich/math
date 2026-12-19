-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Hybrid

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


local instance carrierMeasurable (X : TopCat) : MeasurableSpace X := borel X
local instance carrierBorel (X : TopCat) : BorelSpace X := ⟨rfl⟩

/-- A finite uniform disorder label. Tables have no parity restriction. -/
abbrev Table (κ : Type) (p : ℕ) := κ → (Fin (p+1) → Spin) → ℝ

variable {p L : ℕ}

def gridM (L : ℕ) (i : Fin L) := gridExponents L i.castSucc

lemma gridM_pos (L : ℕ) (i : Fin L) : 0 < gridM L i :=
  gridExponents_pos L i.castSucc

def coinMean (g : κ → ℝ) := FiniteLaw.uniform.expect g

lemma coin_mean (g : κ → ℝ) : FiniteLaw.uniform.expect g = coinMean g := rfl

def edgeVal (L : ℕ) (F : Table κ p) (e : κ) (a : Fin (p+1) → Hierarchy L) :=
  logMean L (FiniteLaw.spinLog (F e)) (gridM L) a

def meanVal (L : ℕ) (F : Table κ p) (a : Fin (p+1) → Hierarchy L) :=
  coinMean fun e => edgeVal L F e a

def edge (F : Table κ p) (x : Hierarchy (L+1)) :=
  coinMean fun e => trialLog L x (gridM L) (FiniteLaw.spinLog (F e))

def unary (F : Table κ p) (x : Hierarchy (L+1)) (j : Fin (p+1)) (a : Fin p → Hierarchy L) :=
  site (meanVal L F) x.toMeasure j a

abbrev control (L p : ℕ) := Fin (p+1) × {a : Fin p → Hierarchy L // ∀ i, FiniteHierarchy L (a i)}

def field (F : Table κ p) (x : Hierarchy (L+1)) (v : control L p) :=
  unary F x v.1 v.2.val

omit [Fintype κ] [Nonempty κ] in
lemma edgeVal_facts (L : ℕ) (F : Table κ p) {B : ℝ} (hb : ∀ e s, |F e s| ≤ B) (e : κ) :
    Continuous (edgeVal L F e) ∧ ∀ a, |edgeVal L F e a| ≤ B :=
  logMean_continuous_bound L _ (FiniteLaw.spinLog_continuous (F e))
    (FiniteLaw.spinLog_bound _ (hb e)) _ (gridM_pos L)

lemma meanVal_facts (L : ℕ) (F : Table κ p) {B : ℝ} (hb : ∀ e s, |F e s| ≤ B) :
    Continuous (meanVal L F) ∧ ∀ a, |meanVal L F a| ≤ B := by
  constructor
  · unfold meanVal coinMean
    simp_rw [FiniteLaw.expect_uniform]
    exact (continuous_finsetSum _ (fun e _ => (edgeVal_facts L F hb e).1)).div_const _
  · intro a
    exact FiniteLaw.abs_expect_le _ (fun e => (edgeVal_facts L F hb e).2 a)

lemma edge_eq (F : Table κ p) {B : ℝ} (hb : ∀ e s, |F e s| ≤ B) (x : Hierarchy (L+1)) :
    edge F x = ∫ a, meanVal L F a ∂Measure.pi (fun _ => x.toMeasure) := by
  let : IsProbabilityMeasure (x.toMeasure : Measure (Hierarchy L)) := x.property
  have h (e : κ) : Integrable (edgeVal L F e) (Measure.pi (fun _ => x.toMeasure)) :=
    Integrable.of_bound (edgeVal_facts L F hb e).1.aestronglyMeasurable B
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact (edgeVal_facts L F hb e).2 a)
  exact (FiniteLaw.integral_expect FiniteLaw.uniform _ (fun a e => edgeVal L F e a) h).symm

lemma secant (F : Table κ p) {B : ℝ} (hb : ∀ e s, |F e s| ≤ B)
    (x q : Hierarchy (L+1)) (A : ℝ)
    (h : ∀ v, field F x v - field F q v ≤ A) :
    edge F x - edge F q ≤ (p+1:ℝ)*A := by
  rw [edge_eq F hb x,edge_eq F hb q]
  let : IsProbabilityMeasure (x.toMeasure : Measure (Hierarchy L)) := x.property
  let : IsProbabilityMeasure (q.toMeasure : Measure (Hierarchy L)) := q.property
  have hm := meanVal_facts L F hb
  exact discrete_secant (meanVal L F) hm.1 hm.2 _ _ (finiteHierarchy_dense L) A
    (fun j a ha => h ⟨j,a,ha⟩)

theorem best_direction (F : Table κ p) {B : ℝ} (hb : ∀ e s, |F e s| ≤ B)
    (x q : Hierarchy (L+1)) {ε : ℝ} (he : 0 < ε) :
    ∃ v, edge F x - edge F q < (p+1:ℝ)*(field F x v - field F q v) + ε := by
  by_contra! h
  have hp : (0:ℝ)<p+1 := by positivity
  have hc := secant F hb x q ((edge F x - edge F q - ε)/(p+1:ℝ))
    (fun v => (le_div_iff₀ hp).mpr (by linarith [h v]))
  field_simp at hc
  linarith

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

