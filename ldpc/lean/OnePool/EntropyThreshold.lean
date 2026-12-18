import OnePool.Conditioned
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

namespace Repeated
open Codes.Envelope
variable {Y : Type} [MeasurableSpace Y]
variable {d m k : ℕ} [NeZero d] [NeZero k]
variable (v : Fin k → Fin d) (w : Fin k → Fin m)
variable (W : ℝ → Fin d → Bool → Measure Y) [∀ h i x, IsProbabilityMeasure (W h i x)]

def graphBits (h : ℝ) (n : ℕ) := codeEntropy (design v w (exactChannel (W h))) n / log 2

def simpleBits (h : ℝ) (n : ℕ) :=
  Simple.average (Simple.simple (fun _ : Fin k => ()) v w n)
    (givenWiring (design v w (exactChannel (W h)))) / n / d / log 2

def Bethe (h : ℝ) (u : Belief) := functional (design v w (exactChannel (W h))) u / log 2

/-- Corollary 1a, in particular on any degraded BMS family. The
identity of sets is pointwise and does not need the degradation order. -/
theorem map_potential (I : Set ℝ) (hs : ∀ h ∈ I, ∀ i, Sym (W h i)) :
    onset I (graphBits v w W) = potential I (Bethe v w W) ∧
    onset I (simpleBits v w W) = potential I (Bethe v w W) := by
  constructor
  · apply pointwise
    intro h hh
    obtain ⟨x,_,_,hm,hl,_⟩ := theorem_one v w (W h) (hs h hh)
    exact ⟨x,hm,hl⟩
  · apply pointwise
    intro h hh
    obtain ⟨x,_,_,hm,_,hl⟩ := theorem_one v w (W h) (hs h hh)
    exact ⟨x,hm,hl⟩

def bitSite (x : Belief) (a : Fin d) (h : ℝ) :=
  remaining fair ((design v w (exactChannel (W h))).root 1 (common k x) a) / log 2

def checkTerm (x : Belief) := (∑ r, OnePool.correction x (atCheck w r).card) / log 2

omit [NeZero d] [NeZero k] in
theorem decomposition (x : Belief) (h : ℝ) :
    Bethe v w W h x = ((∑ a, bitSite v w W x a h) + checkTerm w x) / d := by
  unfold Bethe functional bitSite checkTerm
  rw [← sum_div,← add_div,div_right_comm]
  rfl

/-- GEXIT at every maximizing density-evolution solution. No exchange
of a derivative with a large-graph limit is used here. -/
theorem smooth_channel {h e : ℝ} {E : ℝ → ℝ} {z : Belief} {a : Fin d → ℝ}
    (hs : ∀ᶠ u in 𝓝 h, ∀ i, Sym (W u i))
    (hl : ∀ᶠ u in 𝓝 h, Tendsto (graphBits v w W u) atTop (𝓝 (E u)))
    (best : ∀ y, Bethe v w W h y ≤ Bethe v w W h z)
    (he : HasDerivAt E e h)
    (hg : ∀ i, HasDerivAt (bitSite v w W z i) (a i) h) :
    e = (∑ i, a i) / d := by
  have dominate : ∀ᶠ u in 𝓝 h, ∀ y, Bethe v w W u y ≤ E u := by
    filter_upwards [hs,hl] with u hu ht
    obtain ⟨x,_,_,hm,hx⟩ := Coding.bms v w (W u) hu
    intro y
    exact (hm y).trans_eq (tendsto_nhds_unique hx ht)
  obtain ⟨x,_,_,_,hx⟩ := Coding.bms v w (W h) hs.self_of_nhds
  have hh : E h = Bethe v w W h z :=
    le_antisymm ((tendsto_nhds_unique hl.self_of_nhds hx).trans_le (best x))
      (dominate.self_of_nhds z)
  refine gexit (G:=bitSite v w W z) he hg (hh.trans (decomposition v w W z h)) ?_
  exact dominate.mono fun u hu => (decomposition v w W z u).symm.trans_le (hu z)
end Repeated

namespace Growth
variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
variable {D : ℕ → Lists V K} {C : Counts V K}
variable {Y : Type} [MeasurableSpace Y]
variable (W : ℝ → A → Bool → Measure Y) [∀ h i x, IsProbabilityMeasure (W h i x)]

theorem map_potential (g : Growth D C) (I : Set ℝ) (hs : ∀ h ∈ I, ∀ i, Sym (W h i))
    (s : ℕ → ℕ) (hp : ∀ n, 0 < s n) :
    let B := fun h u => C.data.bethe (exactObs (W h)) u / log 2
    Envelope.onset I (fun h n => codeEntropy ((D n).profile (exactObs (W h))) (s n) / log 2)
      = Envelope.potential I B ∧
    Envelope.onset I (fun h n => (D n).conditioned (exactObs (W h)) (s n) / log 2)
      = Envelope.potential I B := by
  constructor
  · apply Envelope.pointwise
    intro h hh
    obtain ⟨x,_,_,hm,hl⟩ := bounded_lists (W h) g (hs h hh)
    exact ⟨x,hm,(hl s hp).1⟩
  · apply Envelope.pointwise
    intro h hh
    obtain ⟨x,_,_,hm,hl⟩ := bounded_lists (W h) g (hs h hh)
    exact ⟨x,hm,(hl s hp).2⟩
end Growth
end Codes.Density
