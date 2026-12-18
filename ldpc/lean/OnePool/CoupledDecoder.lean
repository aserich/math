import OnePool.FullThreshold
import OnePool.Window
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

open Stability Envelope
local notation "I" => Set.Icc (0:ℝ) 1
variable {Y : Type} [MeasurableSpace Y]
variable (W : ℝ → Bool → Measure Y) [∀ h i, IsProbabilityMeasure (W h i)]

namespace Stability.Coupled
variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)
variable {L Q : Rate Bool} {N w : ℕ}

theorem symmetric_output_limit {K : Bool → Measure Y} [∀ i, IsProbabilityMeasure (K i)]
    (hs : Sym K) {V : Rate Bool} {b : ℝ} (hb : 1 ≤ b) (hV : Chan V b)
    (hi : Invariant complement V) : SymmetricLaw (out fair (Channel.full K ⋆ₛ V)) := by
  intro f hf
  have ht (g : Bias → ℝ) (hg : Continuous g) :
      Tendsto (fun r => av (out fair (finiteObs K r ⋆ₛ V)) g) atTop
        (𝓝 (av (out fair (Channel.full K ⋆ₛ V)) g)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [posterior_test K hb fair hg (half_pos he)] with r hr
    rw [Real.dist_eq]
    exact (hr V hV).trans_lt (half_lt_self he)
  exact tendsto_nhds_unique_of_eventuallyEq
    (ht _ (hf.comp (permute_ct _))) (ht f hf) (Eventually.of_forall fun r =>
      symmetric_output ((finite_block K r).toChan.both hV) ((invariant K hs r).both hi) f hf)

theorem step_symmetric [NeZero w] {h : ℝ} (hh : Sym (W h)) (x : Chain N w) (i) :
    SymmetricLaw (step P (observations W h) x i) := by
  intro f hf
  unfold step
  rw [lawSum_av _ _ _ (hf.comp (permute_ct _)),lawSum_av _ _ _ hf]
  refine Selection.Dist.eq _ fun s => ?_
  split
  · rename_i h'
    let j : Fin (2*N) := ⟨i.val-s.val,h'.2⟩
    have hwin : Invariant complement (window P x j) :=
      by
        intro g
        unfold window pick
        refine Selection.Dist.eq _ fun _ => ?_
        exact P.feed_symm _ g
    unfold response
    rw [lawSum_av _ _ _ (hf.comp (permute_ct _)),lawSum_av _ _ _ hf]
    refine P.edge.eq fun a => ?_
    exact symmetric_output_limit hh (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      (stack_chan (by norm_num) fun _ => window_chan P x j) (stack_invariant fun _ => hwin) f hf
  · exact perfect_sym f hf

/-- Only the eventual-width part of the bound in Theorem 44 is needed.
All lengths are covered for each such width. -/
def UniqueBelow (P : Scheme A R) (Q : ℝ → Rate Bool) :=
  ∀ h ∈ I, h < crossing P Q → ∀ᶠ w : ℕ in atTop, ∀ N > 0, ∀ (_ : NeZero w),
    ∀ x : Chain N w, (∀ i, SymmetricLaw (x i)) → step P (Q h) x = x →
      ∀ i, x i = perfect

theorem saturation_input (F : Family W)
    (k44 : UniqueBelow P (observations W)) :
    KYMP44 P (observations W) (outcome P (observations W)) := by
  intro h hh lt
  filter_upwards [k44 h hh lt,eventually_gt_atTop 0] with w hw hp
  intro N hN
  have h0 : NeZero w := ⟨hp.ne'⟩
  have hc : Chan (observations W h) 2 := by
    simpa only [observations,Fintype.card_bool,Nat.cast_ofNat] using! full_chan (W h)
  have he := fixed_outcome (N:=N) (w:=w) P (observations W) h hc
  refine hw N hN h0 _ ?_ he
  intro i
  exact he ▸ step_symmetric W P (F.sym h hh) (outcome P (observations W) N w h) i
end Stability.Coupled


namespace Repeated
variable {d m k : ℕ} [NeZero d] [NeZero k]
variable (v : Fin k → Fin d) (w : Fin k → Fin m)

/-- The saturation consequence of Corollary 1a. The two cited
inputs concern the concrete window recursion started at zero bias. -/
theorem window_threshold (F : Family W)
    (hj : ∀ i, 2 ≤ (atCheck w i).card) (hv : ∀ i, 2 ≤ (atCheck v i).card)
    (hr : 0 < designRate (scheme v w))
    (k44 : Coupled.UniqueBelow (scheme v w) (observations W))
    (k47 : Coupled.KYMP47 (scheme v w) (observations W)
      (Coupled.outcome (scheme v w) (observations W)))
    (stable : crossing (scheme v w) (observations W) < stability (scheme v w) (observations W)) :
    let T := crossing (scheme v w) (observations W)
    let u := Coupled.outcome (scheme v w) (observations W)
    onset I (graphBits v w (repeatAt W (Fin d))) = ↑T ∧
    onset I (simpleBits v w (repeatAt W (Fin d))) = ↑T ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ width in atTop, ∀ᶠ N in atTop, |Coupled.bp u N width - T| < ε := by
  have g := family_path W v w F hj hv hr
  have h := coupled_bp W v w F hj hv hr _ (Coupled.ordering _ _ g)
    (Coupled.saturation_input W _ F k44) k47 stable
  exact ⟨h.1,(map_gap W v w F hj hv hr).2,h.2⟩
end Repeated
end Codes.Density
