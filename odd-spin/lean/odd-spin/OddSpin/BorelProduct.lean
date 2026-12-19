module
public import OddSpin.MarkedHierarchy

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # A product of independent hierarchy marks
Both the cavity fields and the edge use this operation. The same
product appears pointwise in every genealogical coordinate. -/

variable {k n : ℕ} {m : ℝ} {ms : List ℝ} {T : Shape} {A : Team}

def mag (x : Nested [1]) : Val := ⟨polar x,abs_le.mp (polar_bound x)⟩
@[fun_prop] lemma mag_cont : Continuous mag := polar_cont.subtype_mk _

def vectorLaw (x : Fin k → Spins (m::ms)) : ProbabilityMeasure (Fin k → Spins ms) :=
  ProbabilityMeasure.pi fun j => unroll (x j)

lemma vector_cont : Continuous (@vectorLaw k m ms) :=
  ProbabilityMeasure.continuous_pi.comp (continuous_pi fun j => continuous_apply j)

def combine (k : ℕ) : (rs : List ℝ) → (Fin k → Spins rs) → Spins rs
  | [], v => encodeBit (times (fun j => mag (v j)))
  | _::ms,v => (vectorLaw v).map (combine k ms)

@[fun_prop] lemma combine_cont (k : ℕ) (rs : List ℝ) : Continuous (combine k rs) := by
  induction rs with
  | nil =>
    rw [show combine k [] = (fun v : Fin k → Nested [1] => encodeBit (times (fun j => mag (v j)))) from funext (fun _ => combine.eq_1 ..)]
    exact encode_cont.comp (times_cont.comp (continuous_pi fun j => mag_cont.comp (continuous_apply j)))
  | cons m ms ih =>
    rw [show combine k (m::ms) = (fun v => (vectorLaw (k:=k) (m:=m) (ms:=ms) v).map (combine k ms)) from funext (fun _ => combine.eq_2 ..)]
    exact (ProbabilityMeasure.continuous_map ih).comp (vector_cont (m:=m) (ms:=ms))

lemma end_test (x : Nested [1]) (h : Good n T) (hs : smallSet n A) :
    nestedTest T A x = polar x ^ A.card := by
  obtain ⟨v,hv⟩ := atomic_seq x
  apply tendsto_nhds_unique ((nested_continuous [1] T A).continuousAt.tendsto.comp hv)
  exact ((polar_cont.continuousAt.tendsto.comp hv).pow A.card).congr'
    (Eventually.of_forall fun j => by
      change polar (injectMark (v j)) ^ _ = nestedTest _ _ _
      rw [test_injection,thermal_test _ h hs,polar_atomic])

lemma combined_test (v : Fin k → Spins ms) (h : Good n T) (hs : smallSet n A) :
    nestedTest T A (combine k ms v) = ∏ j, nestedTest T A (v j) := by
  induction ms generalizing A with
  | nil =>
    simp_rw [end_test _ h hs]
    rw [combine,polar_encode]
    rw [Finset.prod_pow]
    rfl
  | cons m ms ih =>
    simp only [nestedTest,combine]
    rw [Finset.prod_comm (s:=Finset.univ)]
    refine Finset.prod_congr rfl fun B hB => ?_
    have hb : smallSet n B := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
      exact hs.sub (Finset.filter_subset _ _)
    change (∫ z, nestedTest T B z ∂((vectorLaw v).map (combine k ms)).toMeasure) = _
    rw [ProbabilityMeasure.toMeasure_map,integral_map
      (combine_cont _ _).measurable.aemeasurable (nested_continuous _ T B).measurable.aestronglyMeasurable]
    simp_rw [ih _ hb,vectorLaw,ProbabilityMeasure.toMeasure_pi]
    exact integral_fintype_prod_eq_prod (fun _ z => nestedTest T B z)

def multiply (k : ℕ) (x : Nested (mesh ms)) := combine k (0::ms) (fun _ => x)

lemma times_box (k : ℕ) (x : Nested (mesh ms)) :
    Moment.Same (borelBox (multiply k x)) ((borelBox x)^k) := by
  apply raw_same (borel_cube _) ((borel_cube _).pow _)
  intro i
  filter_upwards [good_ae _] with T ht
  have he : Tree.raw (borelBox x ^ k) (degree i) T =
      Tree.raw (borelBox x) (degree i) T ^ k := by rw [raw_at,raw_at]; rfl
  rw [he,borel_raw _ ht.toValid,borel_raw _ ht.toValid,borelMoment,borelMoment,multiply]
  rw [combined_test _ ht (range_small _)]
  simp


end
end OddSpin.Literal
