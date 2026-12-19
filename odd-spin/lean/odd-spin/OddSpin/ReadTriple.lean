module
public import OddSpin.RefCheck

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Reading three branch times from a tree -/

open Replica Set

lemma preserving_of_tests {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → Y} (hp : Measurable π)
    (h : ∀ f : Y → ℝ, Test f → (∫ x, f (π x) ∂μ) = ∫ y, f y ∂ν) :
    MeasurePreserving π μ ν := by
  refine ⟨hp,?_⟩
  ext s hs
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Test g := ⟨measurable_const.indicator hs,1,fun y => by
    unfold g; rw [Set.indicator]; split <;> norm_num⟩
  have he := (integral_map hp.aemeasurable hg.meas.aestronglyMeasurable).trans (h g hg)
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  simpa only [g,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,Measure.real] using he

def triple (T : Shape) : Tr := (T 0 1,T 0 2,T 1 2)
def fourthView (T : Shape) : Qu := (triple T,T 2 3)
@[fun_prop] lemma triple_meas : Measurable triple := by unfold triple; fun_prop
@[fun_prop] lemma fourthView_meas : Measurable fourthView := by unfold fourthView; fun_prop

lemma born1 (T : Shape) : born T 1 = T 1 0 := by simp [born]
lemma born2 (T : Shape) : born T 2 = max (T 2 0) (T 2 1) := by
  apply le_antisymm
  · apply ciSup_le
    intro j
    fin_cases j <;> simp
  exact max_le (born_ge (by decide)) (born_ge (by decide))

lemma splitA {T : Shape} {u : ℝ} (h : Valid 2 T) (hu : u ∈ Ico (0:ℝ) 1) :
    triple (add T 2 0 u) = lineA (T 0 1,u) := by
  rw [triple,lineA,add_old (by decide) (by decide),add_rev (by decide),add_rev (by decide),
    show born T 0 = 0 by simp [born],h.refl (by decide),max_eq_right hu.1,min_eq_right hu.2.le]

lemma splitB {T : Shape} {u : ℝ} (h : Valid 2 T) (hu : u ∈ Ico (0:ℝ) 1) :
    triple (add T 2 1 u) = lineB (T 0 1,u) := by
  rw [triple,lineB,add_old (by decide) (by decide),add_rev (by decide),add_rev (by decide),
    born1,h.comm 1 0,h.refl (by decide),min_eq_left (le_max_left _ _),
    min_eq_right (max_le (h.le _ _) hu.2.le)]

lemma read_three : MeasurePreserving triple (law 3) μ₃ := by
  apply preserving_of_tests triple_meas
  intro f hf
  obtain ⟨C,hb⟩ := hf.bd
  rw [grow_integral (f:=fun T => f (triple T)) (by decide : 0 < 2) (hf.meas.comp triple_meas) (fun _ => hb _),
    avg3 hf.meas hb,← two_paths.map_eq,integral_map two_paths.measurable.aemeasurable]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [valid_ae 2] with T hT
    have hA := integral_congr_ae (μ:=Replica.unit)
      (f:=fun u => f (triple (add T 2 0 u))) (g:=fun u => f (lineA (T 0 1,u)))
      (inside_unit.mono (fun _ h => congrArg f (splitA hT h)))
    have hB := integral_congr_ae (μ:=Replica.unit)
      (f:=fun u => f (triple (add T 2 1 u))) (g:=fun u => f (lineB (T 0 1,u)))
      (inside_unit.mono (fun _ h => congrArg f (splitB hT h)))
    simp only [fresh,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,cond3,
      hA,hB,Nat.cast_ofNat]
    ring
  exact (show Measurable (cond3 f) by
    exact ((hf.meas.comp lineA_meas).stronglyMeasurable.integral_prod_right'.measurable.add
      (hf.meas.comp lineB_meas).stronglyMeasurable.integral_prod_right'.measurable).div_const 2).aestronglyMeasurable


end
end OddSpin.Layer
