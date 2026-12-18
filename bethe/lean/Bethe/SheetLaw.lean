module
public import Bethe.AllCovers
public import Bethe.WeakLaw
public import Bethe.SampledLimits

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace SheetMeasure
scoped instance (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
scoped instance (m : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin m)) :=
  ⟨fun _ => trivial⟩
end SheetMeasure

open scoped SheetMeasure
variable (G : Graph)

/-- Each base edge, including a loop, gets its own independent permutation. -/
def draws (n : ℕ) : Measure (G.Sheets (n+1)) :=
  Measure.pi (fun _ : G.E => equiprobable (Equiv.Perm (Fin (n+1))))

instance (n : ℕ) : IsProbabilityMeasure (G.draws n) := by
  unfold draws
  infer_instance

theorem product_law (n : ℕ) : G.draws n = equiprobable (G.Sheets (n+1)) := by
  apply ext_iff_measureReal_singleton.mpr
  intro σ
  rw [measureReal_def,measureReal_def,draws,Measure.pi_singleton]
  simp only [equiprobable,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one,
    prod_const,card_univ,Sheets,Fintype.card_fun,Nat.cast_pow,ENNReal.toReal_pow,ENNReal.toReal_inv,inv_pow]

theorem draw_mean (n : ℕ) (f : G.Sheets (n+1) → ℝ) :
    (∫ σ, f σ ∂G.draws n) = (Dist.uniform _).E f := by
  rw [product_law,equiprobable_integral,Dist.uniform_E]

theorem draw_event (n : ℕ) (p : G.Sheets (n+1) → Prop) :
    (G.draws n).real {σ | p σ} =
      (Dist.uniform _).E (fun σ => if p σ then (1:ℝ) else 0) := by
  rw [← draw_mean]
  have hs : MeasurableSet {σ | p σ} := Set.toFinite _ |>.measurableSet
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Set.indicator,Set.mem_ofPred]

theorem draws_inProb (f : ∀ n : ℕ, G.Sheets (n+1) → ℝ) (b : ℝ)
    (h : Tendsto (fun n => (Dist.uniform _).E fun σ => |f n σ - b|) atTop (𝓝 0)) :
    Sampled.InProb G.draws f b := by
  intro ε hε
  have hh := h.div_const ε
  rw [zero_div] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hh
  rw [draw_event,le_div_iff₀ hε,← Dist.right]
  apply Dist.mono
  intro σ
  split
  next h' => simpa only [one_mul] using h'
  rw [zero_mul];exact abs_nonneg _

end
end Bethe.Graph
