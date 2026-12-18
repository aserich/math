module
public import Selection.Observe
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

open scoped CompactlySupported

/-- Positive, normalized linear average on continuous real tests. -/
structure UnitEval {X : Type} [TopologicalSpace X] (E : Eval X) : Prop where
  add : ∀ {f g : X → ℝ}, Continuous f → Continuous g →
    E (fun x => f x + g x) = E f + E g
  left : ∀ (c : ℝ) {f : X → ℝ}, Continuous f → E (fun x => c * f x) = c * E f
  mono : ∀ {f g : X → ℝ}, Continuous f → Continuous g → (∀ x, f x ≤ g x) → E f ≤ E g
  one : E (fun _ => 1) = 1

theorem UnitEval.of_rules {X : Type} [TopologicalSpace X] {E : Eval X}
    (r : Rules E) (s : Supports E Set.univ) (h : mass E = 1) : UnitEval E :=
  ⟨r.add,r.left,fun hf hg he => s.le r hf hg (fun x _ => he x),h⟩

theorem UnitEval.represent {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {E : Eval X} (h : UnitEval E) :
    ∃ μ : ProbabilityMeasure X, ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂(μ : Measure X) = E f := by
  let B : (X →C_c ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := E f
      map_add' f g := h.add f.continuous g.continuous
      map_smul' c f := h.left c f.continuous
      monotone' f g l := h.mono f.continuous g.continuous l }
  let ν := RealRMK.rieszMeasure B
  have he : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂ν = E f := fun f hf =>
    RealRMK.integral_rieszMeasure B ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩
  have hm := he (fun _ => 1) continuous_const
  rw [h.one,integral_const,smul_eq_mul,mul_one] at hm
  exact ⟨⟨ν,⟨(ENNReal.toReal_eq_one_iff _).mp hm⟩⟩,he⟩

variable {Q : Type} [Fintype Q] {E : Eval (Dist Q)}

def pureLaw (p : Dist Q) : Trial Q := ⟨Measure.dirac p,inferInstance⟩

@[simp] theorem av_pure (p : Dist Q) (f : Dist Q → ℝ) :
    av (pureLaw p) f = f p := integral_dirac _ _

def lawOf (p : Dist Q) (E : Eval (Dist Q)) : Trial Q := by
  classical
  exact if h : UnitEval E then h.represent.choose else pureLaw p

theorem av_lawOf (p : Dist Q) (h : UnitEval E) {f : Dist Q → ℝ} (hf : Continuous f) :
    av (lawOf p E) f = E f := by
  rw [lawOf,dite_eq_left h]
  exact h.represent.choose_spec f hf

theorem law_ct {Z : Type} [TopologicalSpace Z] {G : Z → Trial Q}
    (h : ∀ f : Dist Q → ℝ, Continuous f → Continuous fun z => av (G z) f) :
    Continuous G := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (fun f => (h f f.continuous).continuousAt)

theorem law_tendsto {I : Type*} {l : Filter I} {G : I → Trial Q} {μ : Trial Q}
    (h : ∀ f : Dist Q → ℝ, Continuous f →
      Tendsto (fun z => av (G z) f) l (𝓝 (av μ f))) : Tendsto G l (𝓝 μ) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun f => h f f.continuous)

theorem pureLaw_ct : Continuous (pureLaw (Q := Q)) :=
  law_ct fun _ hf => by simp only [av_pure]; exact hf

def Bary (p : Dist Q) (μ : Trial Q) : Prop := ∀ i, av μ (fun x => x i) = p i

theorem pure_bary (p : Dist Q) : Bary p (pureLaw p) := fun i => av_pure p (fun x => x i)

theorem closed_bary (p : Dist Q) : IsClosed {μ | Bary p μ} := by
  simp only [Bary,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (av_ct (Dist.continuous_apply i)) continuous_const

theorem compact_bary (p : Dist Q) : IsCompact {μ | Bary p μ} :=
  (closed_bary p).isCompact

end
end Selection

