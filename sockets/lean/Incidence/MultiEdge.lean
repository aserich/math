import Incidence.Bias
import Incidence.ChannelFlip
import Incidence.Measurable
import GeneralBMS
open Selection Sockets Finset Filter Topology MeasureTheory OnePool Real
noncomputable section
namespace Codes.MET
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ} {a b : ℝ}

variable (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y) (L : Fin d → Rate Bool)

open Codes.Compare

omit [DecidableEq Y] in
theorem admissible (hb : 2 ≤ b) (hL : ∀ i, Chan (L i) b) :
    (graph v w tag L).Separated b := by
  refine ⟨by linarith,hL,fun _ => (hard_block _).toChan.grow hb,?_,
    fun i => (hard_block _).on_input⟩
  exact localized w (fun _ => Selection.Dist.uniform Unit) (fun _ _ => 1)

def optimizer (z : ℝ) :=
  IsGreatest {u | ∃ x, DE v w tag L x = x ∧ potential v w tag L x = u} z

theorem formula (hb : 2 ≤ b) (hl : ∀ i, Approximable (L i) b) :
    ∃ z, optimizer v w tag L z ∧
      Tendsto (fun n => (graph v w tag L).posteriorEntropy n / log 2) atTop (𝓝 z) ∧
      Tendsto (fun n => dithered v w tag L n / log 2) atTop (𝓝 z) ∧
      ((∀ i, Invariant complement (L i)) →
       Tendsto (fun n => codeEntropy v w tag L n / log 2) atTop (𝓝 z)) := by
  let P := graph v w tag L
  have ha := admissible v w tag L hb fun i => (hl i).1
  obtain ⟨c,⟨⟨μ,hμ,hj⟩,hm⟩,he⟩ :=
    separated ha hl (fun i => atomic ((hard_block _).wider hb))
  have hs := he.div_const (log 2)
  have heq := dither_identity v w tag L (by linarith : 1 ≤ b) fun i => (hl i).1
  refine ⟨c / log 2,⟨⟨μ,?_,?_⟩,?_⟩,hs,?_,fun h => ?_⟩
  · rw [← update,hμ]
  · rw [← objective v w tag L μ (ha.bary ⟨zero_le_one,le_rfl⟩ hμ),hj]
  · rintro _ ⟨x,hx,rfl⟩
    rw [← update] at hx
    rw [← objective v w tag L x (ha.bary ⟨zero_le_one,le_rfl⟩ hx)]
    exact div_le_div_of_nonneg_right (hm ⟨x,hx,rfl⟩) (by positivity)
  · rw [← heq]
    exact hs
  rw [← zero_syndrome v w tag L h,← heq]
  exact hs

variable {Z : Fin d → Type} [∀ i, MeasurableSpace (Z i)]
  (K : ∀ i, Bool → Measure (Z i)) [∀ i x, IsProbabilityMeasure (K i x)]

def channels (i : Fin d) := Codes.Channel.full (K i)

/-- Corollary 3, including arbitrary output spaces (one for each type)
and both of the codeword reductions. Repetition and puncturing are allowed. -/
theorem protograph :
    let U := channels K
    ∃ z, optimizer v w tag U z ∧
      Tendsto (fun n => (graph v w tag U).posteriorEntropy n / log 2) atTop (𝓝 z) ∧
      Tendsto (fun n => dithered v w tag U n / log 2) atTop (𝓝 z) ∧
      ((∀ i, Channel.Sym (K i)) →
       Tendsto (fun n => codeEntropy v w tag U n / log 2) atTop (𝓝 z)) := by
  have hu (i) : Approximable (channels K i) 2 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using! output (K i)
  obtain ⟨z,hz,h1,h2,h3⟩ := formula v w tag _ le_rfl hu
  exact ⟨z,hz,h1,h2,fun hh => h3 fun i => symmetric_full _ (hh i)⟩

theorem one_pool [NeZero k] [NeZero d] {A : Type} [MeasurableSpace A]
    (W : Fin d → Bool → Measure A) [∀ i x, IsProbabilityMeasure (W i x)]
    (hs : ∀ i, Channel.Sym (W i)) :
    let t := fun _ : Fin k => ()
    let U := Coding.exactChannel W
    let P := Coding.design v w U
    ∃ x, SymmetricLaw x ∧ DE v w t U (common k x) = common k x ∧
      optimizer v w t U (functional P x / log 2) ∧
      IsGreatest (Set.range (fun y => functional P y / log 2)) (functional P x / log 2) := by
  let t := fun _ : Fin k => ()
  let U := Coding.exactChannel W
  obtain ⟨x,hx,hb,hm,hl⟩ := Coding.bms v w W hs
  have hu (i) : Approximable (U i) 2 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using! output (W i)
  obtain ⟨z,hz,_,_,hc⟩ := formula v w t _ le_rfl hu
  have he := hc (fun i => symmetric_full _ (hs i))
  refine ⟨x,hx,?_,?_,⟨⟨x,rfl⟩,?_⟩⟩
  · rw [← update]
    exact hb
  · have eq := tendsto_nhds_unique he hl
    exact eq ▸ hz
  rintro _ ⟨y,rfl⟩
  exact hm y
end Codes.MET

