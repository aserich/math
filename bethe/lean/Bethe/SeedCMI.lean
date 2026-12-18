module
public import Bethe.SeedSigma

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Schedule

open GW
variable {I A : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ν : Measure A) [IsProbabilityMeasure ν]
    (R : Schedule I A) {f : (I → A) → X} (hf : Measurable f)


variable (i : I) (b : Bool)

theorem masked (j : I) : MeasurableSet[R.cut i b] {z | R.mask i b z j} := by
  simpa only [Set.mem_univ,and_true] using R.seen i b j Set.univ MeasurableSet.univ

theorem mix_adapted :
    Measurable[(R.cut i b).prod inferInstance] (Function.uncurry (R.mix i b)) := by
  refine @Measurable.of_eval _ _ _ ((R.cut i b).prod inferInstance) _ _ ?_
  intro j E he
  let L : Set (I → A) := {z | R.mask i b z j ∧ z j ∈ E}
  let D : Set (I → A) := {z | R.mask i b z j}
  let U : Set (I → A) := {z | z j ∈ E}
  have eq : (fun c : (I → A) × (I → A) => (Function.uncurry (R.mix i b)) c j) ⁻¹' E =
      (L ×ˢ Set.univ) ∪ (Dᶜ ×ˢ U) := by
    ext z
    by_cases h : R.mask i b z.1 j <;> simp [Function.uncurry,mix,L,D,U,h]
  rw [eq]
  exact ((R.seen i b j E he).prod MeasurableSet.univ).union
    ((R.masked i b j).compl.prod (he.preimage (measurable_pi_apply j)))

theorem kernel_integral {B : Type} [mB : MeasurableSpace B] (g : B × (I → A) → X)
    (hg : Measurable g) (x : X) : Measurable fun z => ∫ r, hit (g (z,r)) x ∂copies I ν :=
  ((hit_meas hg x).stronglyMeasurable.integral_prod_right' (ν:=copies I ν)).measurable

theorem adapted (x : X) :
    Measurable[R.cut i b] fun z => R.posterior ν hf i b z x :=
  kernel_integral (B:=I → A) (mB:=R.cut i b) ν (f ∘ Function.uncurry (R.mix i b))
    (hf.comp (R.mix_adapted i b)) x

/-- The mask formula really gives the conditional expectation of the
indicator of the finite output. At b=true the conditioning algebra
is the earlier data joined with the current input. -/
theorem conditional_expectation (hc : R.Causal) (h : ∃ s, Reads s f) (x : X) :
    (fun z => R.posterior ν hf i b z x) =ᵐ[copies I ν]
      (copies I ν)[fun z => hit (f z) x | R.cut i b] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq
    ((R.cut_le i b).trans (R.history_le i b)) (hit_int _ hf x)
    (fun _ _ _ => ((R.post_m ν hf i b).integ _ x).integrableOn) ?_
    (R.adapted ν hf i b x).aestronglyMeasurable
  intro E hE _
  exact R.conditional_law ν hf i b x hc (R.cut_le i b _ hE) h

def conditional_entropy (m : MeasurableSpace (I → A)) :=
  ∫ z, ∑ y, negMulLog (((copies I ν)[fun a => hit (f a) y | m]) z) ∂copies I ν

theorem entropy_eq (hc : R.Causal) (h : ∃ s, Reads s f) :
    (∫ z, (R.posterior ν hf i b z).H ∂copies I ν) =
      conditional_entropy ν (f:=f) (R.cut i b) := by
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun x => R.conditional_expectation ν hf i b hc h x)] with z hz
  exact sum_congr rfl fun x _ => congrArg negMulLog (hz x)

theorem mutual_information (hc : R.Causal) (h : ∃ s, Reads s f) :
    R.information ν hf i =
      conditional_entropy ν (f:=f) (R.history i false) -
        conditional_entropy ν (f:=f) (R.history i false ⊔
          MeasurableSpace.comap (fun z => z i) inferInstance) := by
  rw [information]
  unfold delta
  rw [integral_sub (Dist.int_entropy _ (R.post_m ν hf i false))
    (Dist.int_entropy _ (R.post_m ν hf i true)),R.entropy_eq ν hf i false hc h,
    R.entropy_eq ν hf i true hc h]
  rfl

end Schedule
end
end Bethe.Reveal
