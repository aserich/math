module
public import Bethe.Uniqueness

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


section
variable {A : Type} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]

def equiprobable (A : Type) [MeasurableSpace A] [Fintype A] : Measure A :=
  (↑(Fintype.card A):ℝ≥0∞)⁻¹ • Measure.count

theorem equiprobable_nn (A : Type) [Fintype A] [Nonempty A] :
    (↑(Fintype.card A):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=A)).ne'

instance equiprobable_prob [Nonempty A] : IsProbabilityMeasure (equiprobable A) := by
  constructor
  rw [equiprobable,smul_apply,smul_eq_mul,Measure.count_apply_finite _
    (Set.finite_univ : (Set.univ : Set A).Finite)]
  simp only [Set.Finite.toFinset_univ,card_univ]
  exact ENNReal.inv_mul_cancel (equiprobable_nn _) (ENNReal.natCast_ne_top _)

theorem equiprobable_integral (f : A → ℝ) :
    (∫ v, f v ∂equiprobable A) = (∑ v, f v) / (Fintype.card A:ℝ) := by
  rw [equiprobable,integral_smul_measure,integral_count,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

theorem equiprobable_lin (f : A → ℝ≥0∞) :
    (∫⁻ v, f v ∂equiprobable A) = (↑(Fintype.card A):ℝ≥0∞)⁻¹ * ∑ v, f v := by
  rw [equiprobable,lintegral_smul_measure,lintegral_count,tsum_fintype,smul_eq_mul]

theorem equiprobable_all {p : A → Prop} (h : ∀ᵐ v ∂equiprobable A, p v) : ∀ v, p v := by
  intro v
  by_contra h'
  have he := measure_mono_null (μ:=equiprobable A) (s:={v}) (Set.singleton_subset_iff.mpr
    (show v ∈ {a | ¬p a} from h')) (ae_iff.mp h)
  rw [equiprobable,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one] at he
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) he

end
namespace Graph
variable (G : Graph)

instance measurable_vertices : MeasurableSpace G.V := ⊤
instance discrete_vertices : DiscreteMeasurableSpace G.V := ⟨fun _ => trivial⟩
instance singleton_vertices : MeasurableSingletonClass G.V := ⟨fun _ => trivial⟩

def portSet (v : G.V) := (G.ports v).image number
def stepTo (v : G.V) (i : ℕ) : G.V := Function.extend (number (A:=G.Dart)) G.dst (fun _ => v) i
def stepBack (_v : G.V) (i : ℕ) := Function.extend (number (A:=G.Dart))
  (fun z => number (G.rev z)) (fun _ => 0) i

@[simp] theorem stepTo_num (v : G.V) (z : G.Dart) : G.stepTo v (number z) = G.dst z :=
  number_inj.extend_apply _ _ _
@[simp] theorem stepBack_num (v : G.V) (z : G.Dart) :
    G.stepBack v (number z) = number (G.rev z) := number_inj.extend_apply _ _ _

@[simp] theorem num_port (v : G.V) (z : G.Dart) : number z ∈ G.portSet v ↔ G.src z = v := by
  simp [portSet,number_inj.eq_iff]

theorem vertex_sum {A : Type*} [AddCommMonoid A] (f : G.V → ℕ → A) :
    (∑ v, ∑ i ∈ G.portSet v, f v i) = ∑ z, f (G.src z) (number z) := by
  rw [← sum_fiberwise (univ : Finset G.Dart) G.src]
  refine sum_congr rfl fun v _ => ?_
  rw [portSet,sum_image number_inj.injOn]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_ports.mp hz]

theorem vertex_rev (f : G.V → ℕ → ℝ≥0∞) :
    (∫⁻ v, ∑ i ∈ G.portSet v, f v i ∂equiprobable G.V) =
    ∫⁻ v, ∑ i ∈ G.portSet v, f (G.stepTo v i) (G.stepBack v i) ∂equiprobable G.V := by
  rw [equiprobable_lin,equiprobable_lin,G.vertex_sum f,
    G.vertex_sum (fun v i => f (G.stepTo v i) (G.stepBack v i))]
  simp only [stepTo_num,stepBack_num]
  congr 1
  simpa only [show ∀ z, G.reversePerm z = G.rev z from fun z => rfl,src_rev] using
    (Equiv.sum_comp G.reversePerm (fun z => f (G.src z) (number z))).symm

end Graph
end
end Bethe
