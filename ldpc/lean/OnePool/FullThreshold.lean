import OnePool.EntropyThreshold
import OnePool.PotentialThreshold
import Blackwell
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density


open ProbabilityTheory
open Stability Envelope
local notation "I" => Set.Icc (0:ℝ) 1
variable {Y : Type} [MeasurableSpace Y]
variable (W : ℝ → Bool → Measure Y) [∀ h i, IsProbabilityMeasure (W h i)]

/-- Entropy-parametrized BMS family above a common measurable alphabet.
Information loss is witnessed by an actual Markov kernel. -/
structure Family : Prop where
  sym : ∀ h ∈ I, Sym (W h)
  entropy : ∀ h ∈ I, remaining fair (Channel.full (W h)) / log 2 = h
  degraded : ∀ h ∈ I, ∀ t ∈ I, h ≤ t → ∃ D : Kernel Y Y, IsMarkovKernel D ∧ After (W h) (W t) D

def observations (h : ℝ) := Channel.full (W h)

abbrev repeatAt (A : Type) (h : ℝ) (_ : A) := W h
variable {A R : Type} [Fintype A] [Fintype R]

theorem path_of (P : Scheme A R) (F : Family W)
    (hj : ∀ i, 0 < P.j i) (hv : ∀ i, 2 ≤ P.v i) (hr : 0 < designRate P)
    (hx : ∀ h ∈ I, ∃ z, SymmetricLaw z ∧ P.B (fun _ => observations W h) z = z ∧
      ∀ x, P.bethe (fun _ => observations W h) x ≤ P.bethe (fun _ => observations W h) z) :
    Stability.Path P (observations W) := by
  refine ⟨hj,hv,hr,?_,?_,?_,?_,hx⟩
  · intro h _
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using! full_chan (W h)
  · exact fun h hh => (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp (F.entropy h hh)
  · intro h hh t ht hle
    obtain ⟨D,hD,hA⟩ := F.degraded h hh t ht hle
    exact blackwell _ _ D hA
  · exact fun h hh => P.B_symmetric (fun _ => W h) (fun _ => F.sym h hh)

namespace Growth
variable {V : A → ℕ} {K : R → ℕ} {D : ℕ → Lists V K} {C : Counts V K}

theorem family_path (g : Growth D C) (F : Family W)
    (hj : ∀ i, 2 ≤ K i) (hv : ∀ i, 2 ≤ V i) (hr : 0 < designRate C.data) :
    Stability.Path C.data (observations W) := by
  refine path_of W _ F (fun i => Nat.sub_pos_of_lt (hj i)) hv hr ?_
  intro h hh
  obtain ⟨z,hz,hb,hm,_⟩ := bms (fun _ => W h) g (fun _ => F.sym h hh)
  exact ⟨z,hz,hb,hm⟩

theorem map_gap (g : Growth D C) (F : Family W)
    (hj : ∀ i, 2 ≤ K i) (hv : ∀ i, 2 ≤ V i) (hr : 0 < designRate C.data)
    (s : ℕ → ℕ) (hp : ∀ n, 0 < s n) :
    let L := fun h => exactObs (repeatAt W A h)
    let T := crossing C.data (observations W)
    onset I (fun h n => codeEntropy ((D n).profile (L h)) (s n) / log 2) = ↑T ∧
    onset I (fun h n => (D n).conditioned (L h) (s n) / log 2) = ↑T := by
  have he := (family_path W g F hj hv hr).potential_gap
  obtain ⟨hl,hu⟩ := map_potential (repeatAt W A) g I (fun h hh _ => F.sym h hh) s hp
  exact ⟨hl.trans he,hu.trans he⟩
end Growth

namespace Repeated
variable {d m k : ℕ} [NeZero d] [NeZero k]
variable (v : Fin k → Fin d) (w : Fin k → Fin m)

theorem family_path (F : Family W)
    (hj : ∀ i, 2 ≤ (atCheck w i).card) (hv : ∀ i, 2 ≤ (atCheck v i).card)
    (hr : 0 < designRate (scheme v w)) : Stability.Path (scheme v w) (observations W) := by
  refine path_of W _ F (fun i => Nat.sub_pos_of_lt (hj i)) hv hr ?_
  intro h hh
  obtain ⟨z,hz,hb,hm,_⟩ := Coding.bms v w (fun _ => W h) (fun _ => F.sym h hh)
  let L : Fin d → Rate Bool := fun _ => observations W h
  refine ⟨z,hz,(fixed_iff v w L z).mp hb,fun x => ?_⟩
  rw [← functional_eq v w L,← functional_eq v w L]
  exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (hm x)

theorem threshold_forms (F : Family W) :
    let B := fun h x => (scheme v w).bethe (fun _ => observations W h) x / log 2
    onset I (graphBits v w (repeatAt W (Fin d))) = Envelope.potential I B ∧
    onset I (simpleBits v w (repeatAt W (Fin d))) = Envelope.potential I B := by
  have he (h x) : Bethe v w (repeatAt W (Fin d)) h x =
      (scheme v w).bethe (fun _ => observations W h) x / log 2 :=
    congrArg (· / log 2) (functional_eq _ _ _ _)
  have ht := map_potential v w (repeatAt W (Fin d)) I (fun h hh _ => F.sym h hh)
  simp_rw [funext fun h => funext (he h)] at ht
  exact ht

theorem map_gap (F : Family W)
    (hj : ∀ i, 2 ≤ (atCheck w i).card) (hv : ∀ i, 2 ≤ (atCheck v i).card)
    (hr : 0 < designRate (scheme v w)) :
    let T := crossing (scheme v w) (observations W)
    onset I (graphBits v w (repeatAt W (Fin d))) = ↑T ∧
    onset I (simpleBits v w (repeatAt W (Fin d))) = ↑T := by
  have he := (family_path W v w F hj hv hr).potential_gap
  obtain ⟨hl,hu⟩ := threshold_forms W v w F
  exact ⟨hl.trans he,hu.trans he⟩

theorem coupled_bp (F : Family W)
    (hj : ∀ i, 2 ≤ (atCheck w i).card) (hv : ∀ i, 2 ≤ (atCheck v i).card)
    (hr : 0 < designRate (scheme v w))
    (u : Coupled.Profile) (ho : Coupled.Ordered u)
    (k44 : Coupled.KYMP44 (scheme v w) (observations W) u)
    (k47 : Coupled.KYMP47 (scheme v w) (observations W) u)
    (stable : crossing (scheme v w) (observations W) < stability (scheme v w) (observations W)) :
    let T := crossing (scheme v w) (observations W)
    onset I (graphBits v w (repeatAt W (Fin d))) = ↑T ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ N in atTop, |Coupled.bp u N w - T| < ε :=
  Coupled.saturation (family_path W v w F hj hv hr) u ho k44 k47 stable
    (threshold_forms W v w F).1
end Repeated
end Codes.Density
