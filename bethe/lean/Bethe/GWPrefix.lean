module
public import Bethe.GWValue
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

theorem map_prob {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A)
    [IsProbabilityMeasure μ] {f : A → B} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

namespace Orchard
abbrev Addr := List ℕ

variable {A : Type} [MeasurableSpace A] {μ ν : Measure (Orchard A)} {d n m : ℕ}

def pin (n : ℕ) (l : Addr) := if l.length ≤ n then l else []
def slice (n : ℕ) (x : Orchard A) := x ∘ pin n

@[fun_prop] theorem mslice (n : ℕ) : Measurable (slice (A:=A) n) :=
  Measurable.of_eval fun l => measurable_pi_apply (pin n l)

omit [MeasurableSpace A] in
theorem cuts (x : Orchard A) (d : ℕ) {l : Addr} (h : l.length ≤ d) :
    slice d x l = x l := by simp [slice,pin,h]

omit [MeasurableSpace A] in
@[simp] theorem slice_head (x : Orchard A) (n : ℕ) : slice n x [] = x [] :=
  cuts x n (Nat.zero_le _)

theorem depth (I : Finset Addr) (i : I) : i.val.length ≤ I.sup List.length :=
  Finset.le_sup (f:=List.length) i.property

theorem small_image (I : Finset Addr) (n : ℕ) :
    (I.image (pin n)).sup List.length ≤ n := by
  refine Finset.sup_le fun i hi => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  unfold pin;split <;> simp_all

def marginal (μ : Measure (Orchard A)) (I : Finset Addr) : Measure (I → A) :=
  μ.map (I.restrict («π»:=fun _ => A))

instance [IsProbabilityMeasure μ] (I : Finset Addr) : IsProbabilityMeasure (marginal μ I) :=
  map_prob μ I.measurable_restrict

theorem determines [IsProbabilityMeasure μ] (h : ∀ I, marginal μ I = marginal ν I) : μ = ν :=
  IsProjectiveLimit.unique (α:=fun _ : Addr => A) (P:=marginal μ) (μ:=μ) (ν:=ν)
    (fun _ => rfl) (fun I => (h I).symm)

theorem same_marginal {I : Finset Addr} (hi : I.sup List.length ≤ d)
    (he : μ.map (slice d) = ν.map (slice d)) : marginal μ I = marginal ν I := by
  have hh : (I.restrict («π»:=fun _ => A)) ∘ slice d = I.restrict := by
    funext x i
    exact cuts x d ((depth I i).trans hi)
  have hk := congrArg (fun m => Measure.map (I.restrict («π»:=fun _ => A)) m) he
  simpa only [marginal,Measure.map_map I.measurable_restrict (mslice d),hh] using hk

theorem same_slice [IsProbabilityMeasure μ]
    (he : ∀ I : Finset Addr, I.sup List.length ≤ d → marginal μ I = marginal ν I) :
    μ.map (slice d) = ν.map (slice d) := by
  let _ := map_prob μ (mslice d)
  apply determines
  intro I
  let J := I.image (pin d)
  let a (i : I) : J := ⟨pin d i.val,mem_image_of_mem _ i.property⟩
  let f (z : J → A) : I → A := z ∘ a
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (a i)
  have hh := congrArg (Measure.map f) (he J (small_image I d))
  unfold marginal at *
  rw [Measure.map_map hf J.measurable_restrict,Measure.map_map hf J.measurable_restrict] at hh
  rw [Measure.map_map I.measurable_restrict (mslice d),Measure.map_map I.measurable_restrict (mslice d)]
  exact hh

theorem unique [IsProbabilityMeasure μ] (h : ∀ d, μ.map (slice d) = ν.map (slice d)) :
    μ = ν := determines (fun _ => same_marginal le_rfl (h _))

end Orchard
end
end Bethe.GW
