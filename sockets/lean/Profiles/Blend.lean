module
public import Profiles.Tail
public import Profiles.Reports

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}

open MeasureTheory
variable [Fintype Q] [Nonempty Q] {x : I → Trial Q} {f : Selection.Dist Q → ℝ}

theorem finite_test {X : Type} [TopologicalSpace X] {f : X → ℝ}
    {s : Set X} (hs : IsCompact s) (hf : Continuous f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ s, |f x| ≤ c := by
  obtain ⟨c,hc⟩ := (hs.image hf.abs).bddAbove
  exact ⟨max c 0,le_max_right _ _,fun x hx =>
    (hc (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

omit [Nonempty Q] in
theorem av_bound (hf : Continuous f) : ∃ c : ℝ, ∀ p : Trial Q, |av p f| ≤ c := by
  obtain ⟨c,_,hc⟩ := finite_test isCompact_univ (av_ct hf)
  exact ⟨c,fun p => hc p (Set.mem_univ _)⟩

structure Mix (w : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  prob : HasSum w 1

def blend (w : I → ℝ) (x : I → Trial Q) :=
  lawOf (Selection.Dist.uniform Q) (fun f => ∑' i, w i * av (x i) f)

namespace Mix

omit [Nonempty Q] in
theorem sum (h : Mix w) (x : I → Trial Q) (hf : Continuous f) :
    Summable fun i => w i * av (x i) f := by
  obtain ⟨c,hc⟩ := av_bound hf
  apply dominated (h.prob.mul_right c).summable
  intro i
  rw [abs_mul,abs_of_nonneg (h.nn _)]
  exact mul_le_mul_of_nonneg_left (hc _) (h.nn _)

omit [Nonempty Q] in
theorem unit (h : Mix w) (x : I → Trial Q) :
    UnitEval (fun f => ∑' i, w i * av (x i) f) where
  add := by
    intro f g hf hg
    simp only [av_add _ hf hg,mul_add]
    exact (h.sum x hf).tsum_add (h.sum x hg)
  left := by
    intro c f hf
    simp only [av_left]
    rw [← tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  mono := by
    intro f g hf hg he
    exact (h.sum x hf).tsum_le_tsum (fun i =>
      mul_le_mul_of_nonneg_left (av_mono _ hf hg he) (h.nn _)) (h.sum x hg)
  one := by simp only [av_const,mul_one,h.prob.tsum_eq]

theorem formula (h : Mix w) (x : I → Trial Q) (hf : Continuous f) :
    HasSum (fun i => w i * av (x i) f) (av (blend w x) f) := by
  rw [blend,av_lawOf _ (h.unit x) hf]
  exact (h.sum x hf).hasSum

theorem limit {y : Z → I → Trial Q} (h : Mix w) (g : ∀ z, Mix (μ z))
    (hw : ∀ i, Tendsto (fun z => μ z i) L (𝓝 (w i)))
    (hx : ∀ i, Tendsto (fun z => y z i) L (𝓝 (x i))) :
    Tendsto (fun z => blend (μ z) (y z)) L (𝓝 (blend w x)) := by
  apply law_tendsto
  intro F hF
  obtain ⟨c,hc⟩ := av_bound hF
  simpa only [fun z => ((g z).formula (y z) hF).tsum_eq,(h.formula x hF).tsum_eq] using
    weighted_sum (fun z => (g z).prob) (fun z => (g z).nn) h.nn hw h.prob tendsto_const_nhds
      (μ := fun z i => av (y z i) F) (w := fun i => av (x i) F)
      (fun i => (av_ct hF).continuousAt.tendsto.comp (hx i))
      (fun _ _ => hc _) (fun _ => hc _)

end Mix

end
end Profiles

