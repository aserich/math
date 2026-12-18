module
public import OnePool.ListUnits

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Increment
open Sockets Selection
variable {S Q Y : Type} [Fintype S] [Nonempty S] [Fintype Q] [DecidableEq Y]
    {n k N : ℕ} [NeZero n] [NeZero N] {M : Model S Q k} {tag : Fin k → Y}
    {b C t δ ε η h c : ℝ} {I : Finset (Fin n)} {A : Sheet Q k n}

/-- For a raw gain comparison the canonical matching has multiplier one and
no test component. The cost of the pins is independent of the vacancy ratio. -/
theorem chart (r : Ready M tag b) (D : Buffers I k) (N : ℕ) [NeZero N] :
    |pinTotal M tag (cold Q k (grown I)) N -
     (pinTotal M tag (cold Q k D.base) N +
       (joint (chance tag (grown I))).E (actualPay M tag D N))| ≤
       losses k n N b 0 (Fintype.card S) := by
  let Ψ : Tests Q k := fun _ _ _ => 0
  have hb : Balanced Ψ := by
    refine ⟨fun _ => continuous_const,fun μ => ?_⟩
    simp [penaltySum,Ψ,av_const]
  have hi (j μ p) : inspectAt M Ψ j μ p = 0 := by
    simp only [inspectAt,Ψ,Selection.Dist.const]
  have hz (ρ : Pattern k) : actualTest M tag D N Ψ ρ = 0 := by
    have hh := r.trace_atomic (legal_cold D.base r.ge) N D.slots (r.star ρ)
    unfold actualTest updatedTest
    simp only [hi,hh.const,mul_zero,sum_const_zero]
  have hx := r.bill_bound D hb (C:=0) le_rfl (fun j μ p => by simp [hi])
    (show |(1:ℝ)| ≤ 1 by simp) N
  unfold bill at hx
  simp only [one_mul,hz,sub_zero,Selection.Dist.add,Selection.Dist.const] at hx
  exact hx

omit [NeZero N] [NeZero n] [Nonempty S] in
theorem aligned (M : Model S Q k) (hA : (free A).Nonempty)
    (e : Design n tag) (q : Selection.Dist (Config S n)) :
    Aligned tag (population M hA e q) := by
  intro i j hij
  apply av_ext
  intro f hf
  rw [population_av M _ _ _ _ hf,population_av M _ _ _ _ hf,target,target,routes_equal hij]

omit [NeZero N] in
theorem at_population (r : Ready M tag b) (hA : (free A).Nonempty) (N : ℕ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hw : ∀ μ, Aligned tag μ → insertion M t μ ≤ c) :
    rowBenchmark M tag hA N (insertion M t) ≤ c := by
  unfold rowBenchmark
  apply le_trans _ ((wireLaw n tag).const c).le
  apply Selection.Dist.mono
  intro e
  apply le_trans _ (av_const (netLaw M A e N) c).le
  exact (av_mean _).mono ((r.sound.insertion_ct ht).comp (population_ct M hA e))
    continuous_const (fun q => hw _ (aligned M hA e q))


/-- The unscaled size increment, with no stationarity or penalty term.
Only the old-row and new-star product approximations enter. -/
theorem estimate (r : Ready M tag b) (D : Buffers I k) (hz : δ*n ≤ Iᶜ.card)
    (old : Accurate M tag n N k b δ ε)
    (star : ∀ ρ, Fits M tag n N b δ ε (rootPay M.prior (starObs M ρ))) :
    let t := ((grown I).card:ℝ)/(n+1:ℝ)
    |pinTotal M tag (cold Q k (grown I)) N - pinTotal M tag (cold Q k I) N -
       rowBenchmark M tag (D.base_free Q) N (insertion M t)| ≤
        2*ε + losses k n N b 0 (Fintype.card S) := by
  intro t
  let P := chance tag (grown I)
  have hc : Choice P M.routing t := by
    unfold t
    rw [r.routing,← Nat.cast_succ];exact chance_law _ _
  have ht := level_mem I
  have ha :
      |pinTotal M tag (cold Q k I) N - pinTotal M tag (cold Q k D.base) N -
        k*rowBenchmark M tag (D.base_free Q) N (H M.factor)| ≤ ε := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using old _ _
      (legal_cold _ r.ge) (legal_cold _ r.ge) (D.size Q hz) (D.base_free Q)
      D.g _ (D.install M) (fun _ => r.fac.wider (roof_ge _ r.ge))
  have hs (ρ) : |actualPay M tag D N ρ - idealPay M tag (D.base_free Q) N ρ| ≤ ε :=
    star ρ _ (legal_cold _ r.ge) (D.size Q hz) (D.base_free Q)
      D.slots D.slots_inj (D.unused Q)
  have hm := (joint P).abs_bound hs
  have hw := benchmark_mean M tag (D.base_free Q) N
  have hh := H_ct r.fac.toRegular
  have hp := r.sound.insertion_ct ht
  unfold idealPay at hm
  rw [Selection.Dist.sub,r.mean_pay (D.base_free Q) N hc ht,
    hw.add hp (g := fun μ => k * H M.factor μ) (continuous_const.mul hh),hw.left _ hh] at hm
  have hq := chart r D N
  unfold t
  unfold P at hm
  rw [abs_le] at ha hm hq ⊢
  constructor <;> linarith only [ha.1,ha.2,hm.1,hm.2,hq.1,hq.2]

omit [NeZero n] [NeZero N] in
theorem comparisons (r : Ready M tag b) (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      ∀ (I : Finset (Fin n)) (D : Buffers I k), δ*n ≤ Iᶜ.card →
      let t := ((grown I).card:ℝ)/(n+1:ℝ)
      |pinTotal M tag (cold Q k (grown I)) N - pinTotal M tag (cold Q k I) N -
        rowBenchmark M tag (D.base_free Q) N (insertion M t)| ≤
        2*ε + losses k n N b 0 (Fintype.card S) := by
  have hp := eventually_all.mpr fun ρ : Pattern k =>
    r.fits hδ hh he (rootPay_ct M.prior (r.star ρ) k)
  filter_upwards [r.inserts hδ hh he k,hp] with n ho hu _ N _ hN I D hz
  exact estimate r D hz (ho N hN) (fun ρ => hu ρ N hN)

end Increment
end Codes.Density
