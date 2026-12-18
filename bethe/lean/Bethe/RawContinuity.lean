module
public import Bethe.RawThresholds

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

open Tree.Ball
variable {μ : Measure (Root c W)} [IsProbabilityMeasure μ] {A : Finset ℝ}
  {U : ℕ → Tree} {hc : 0 < c} {hW : 0 ≤ W} {D : Lens W}


theorem weak.unit (h : weak μ hc hW U) (hA : ∀ t ∈ A, t ∉ singular (catalogue μ))
    (r : ℕ) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    Tendsto (fun n => (U n).test (thresholds A) r f) atTop
      (𝓝 (∫ v, f (v.1.code (thresholds A) r v.2) ∂μ)) := by
  let L := ambient hc hW
  let e (n : ℕ) (T : Tree) := 1 - sm A r (fun _ => 1) n T
  have he : Tendsto (fun n => 1 - smoothAvg L μ A r (fun _ => 1) n) atTop (𝓝 0) := by
    simpa using (clear_limit L hA r one_bounded).const_sub 1
  have hh := clear_limit L hA r hf
  have ht (n : ℕ) : Tendsto (fun i => sm A r f n (U i)) atTop
      (𝓝 (smoothAvg L μ A r f n)) := h _ _ _ (smooth_test A r n hf)
  have he' (n : ℕ) : Tendsto (fun i => e n (U i)) atTop
      (𝓝 (1 - smoothAvg L μ A r (fun _ => 1) n)) :=
    (h _ _ _ (smooth_test A r n one_bounded)).const_sub 1
  have hl := hh.sub he
  have hu := hh.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine two_limits hl hu (fun n => (ht n).sub (he' n)) (fun n => (ht n).add (he' n))
    (fun n i => ?_) (fun n i => ?_)
  · exact sub_le_comm.mp (abs_sub_le_iff.mp (sm_gap (U i) A r n hf)).2
  exact sub_le_iff_le_add'.mp (abs_le.mp (sm_gap (U i) A r n hf)).2

theorem weak.threshold (h : weak μ hc hW U) (hA : ∀ t ∈ A, t ∉ singular (catalogue μ)) :
    reads μ U (thresholds A) := by
  intro r C f hf
  have hh : 0 < C+1 := by linarith only [abs_nonneg (f 0),hf 0]
  have hm (i : ℕ) : |f i/(C+1)| ≤ 1 := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh];linarith only [hf i]
  simpa only [Tree.test,integral_div,div_mul_cancel₀ _ hh.ne'] using
    (h.unit hA r hm).mul_const (C+1)

theorem weak.nested (h : weak μ hc hW U) : ∃ D : Lens W, ∀ n, reads μ U (D.P n) := by
  choose A ha hb using fun n => cuts_exist (catalogue μ) W (Tree.bias_pos n)
  let B (n : ℕ) := (range (n+1)).biUnion A
  have he (n : ℕ) : ∀ t ∈ B n, t ∉ singular (catalogue μ) := by
    intro t ht
    obtain ⟨k,_,h'⟩ := mem_biUnion.mp ht
    exact ha k _ h'
  have hm {n m : ℕ} (h : m ≤ n) : B m ⊆ B n := by
    intro t ht
    obtain ⟨k,hk,h'⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨k,range_mono (Nat.succ_le_succ h) hk,h'⟩
  have hsub {L J : Finset ℝ} (h : L ⊆ J) (x y : ℝ)
      (e : (thresholds J).mark x = (thresholds J).mark y) :
      (thresholds L).mark x = (thresholds L).mark y :=
    (same_thresholds _ _ _).mpr fun t ht => (same_thresholds _ _ _).mp e t (h ht)
  have hn (n : ℕ) : (thresholds (B n)).Fine W (Tree.bias n) := by
    have hi : A n ⊆ B n := fun _ h => mem_biUnion.mpr ⟨n,by simp,h⟩
    exact fun x hx y hy k => hb n x hx y hy (hsub hi _ _ k)
  exact ⟨⟨fun n => thresholds (B n),fun hh => hsub (hm hh),hn⟩,fun n => h.threshold (he n)⟩

/-- Automatic unimodularity. The input is just a probability on rooted
trees with a weak limit property. Auxiliary coordinates are discarded
before testing transport. -/
theorem weak.reversible (h : weak μ hc hW U) : Reversible (μ.map (erase hc)) := by
  obtain ⟨D,hD⟩ := h.nested
  exact (D.balanced (ambient hc hW) hD).reversible hc

def weak.law (h : weak μ hc hW U) : Law c W :=
  have : IsProbabilityMeasure (μ.map (erase hc)) :=
    ⟨by rw [Measure.map_apply (merase hc) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  h.reversible.law

theorem weak.test (h : weak μ hc hW U) (P : Paint) (r : ℕ) (f : ℕ → ℝ) :
    h.law.tree.test P r f = ∫ v, f (v.1.code P r v.2) ∂μ := by
  rw [Law.test_eq]
  change (∫ v, f (v.1.code P r v.2) ∂μ.map (erase hc)) = _
  rw [integral_map (merase hc).aemeasurable (meas_discrete f (mcodes P r)).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun s =>
    congrArg f (same_code (a:=plain hc s.1) (b:=s.1) rfl rfl rfl P r s.2))

theorem weak.local (h : weak μ hc hW U) : h.law.tree.Local U W := by
  obtain ⟨D,hD⟩ := h.nested
  intro δ hδ
  obtain ⟨n,hn⟩ := (Tree.bias_lim.eventually (gt_mem_nhds hδ)).exists
  refine ⟨D.P n,fun x hx y hy e => (D.fine n x hx y hy e).trans hn,?_⟩
  intro r f hf
  rw [h.test]
  exact hD n r 1 f hf

end
end Bethe.Net
