module
public import Sockets.Prototype

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]
  {M : Model S Q k} {Ψ : Tests Q k} {α₀ : ℝ} [NeZero N]

variable {h c : ℝ} {U : (Fin k → Trial Q) → Dist S → ℝ}

/-- Simultaneous estimates, uniform in the locations of the live factors. -/
structure Precise (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) [NeZero n]
    (N : ℕ) (b δ ε : ℝ) (Ψ : Tests Q k) : Prop where
  old : Accurate M tag n N k b δ ε
  pay : ∀ ρ, Fits M tag n N b δ ε (rootPay M.prior (starObs M ρ))
  test : ∀ ρ j, StableTest M tag n N (k+1) b δ ε (starObs M ρ) (inspectAt M Ψ j)

omit [NeZero n] [NeZero N] in
theorem Ready.precise (l : Ready M tag b) (hΨ : Balanced Ψ)
    (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      Precise M tag n N b δ ε Ψ := by
  have hp := eventually_all.mpr fun ρ : Pattern k => l.fits hδ hh he (rootPay_ct M.prior (l.star ρ) k)
  have ht := eventually_all.mpr fun ρ : Pattern k => eventually_all.mpr fun j : Fin k =>
    l.stable (l.star ρ) (hΨ.inspect_ct M j) (k+1) hδ hh he
  filter_upwards [l.inserts hδ hh he k,hp,ht] with n ho hu hv _ N _ hN
  exact ⟨ho N hN,fun ρ => hu ρ N hN,fun ρ j => hv ρ j N hN⟩

omit [NeZero n] [DecidableEq Y] in
theorem Buffers.size (Bf : Buffers I k) (Q : Type) (hz : δ*n ≤ Iᶜ.card) :
    δ*n ≤ (free (cold Q k Bf.base)).card := by
  rw [free_cold]
  exact hz.trans (Nat.cast_le.mpr (card_le_card Bf.idle_subset))

omit [NeZero N] in
theorem Precise.subtract (r : Precise M tag n N b δ ε Ψ) (l : Ready M tag b)
    (Bf : Buffers I k) (hz : δ*n ≤ Iᶜ.card) :
    |pinTotal M tag (cold Q k I) N - pinTotal M tag (cold Q k Bf.base) N -
      k * rowBenchmark M tag (Bf.base_free Q) N (H M.factor)| ≤ ε := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using r.old _ _
    (legal_cold _ l.ge) (legal_cold _ l.ge) (Bf.size Q hz) (Bf.base_free Q)
    Bf.g _ (Bf.install M) (fun _ => l.fac.wider (roof_ge _ l.ge))

omit [NeZero N] in
theorem Precise.payment (r : Precise M tag n N b δ ε Ψ) (l : Ready M tag b)
    (Bf : Buffers I k) (hz : δ*n ≤ Iᶜ.card) (ρ : Pattern k) :
    |actualPay M tag Bf N ρ - idealPay M tag (Bf.base_free Q) N ρ| ≤ ε :=
  r.pay ρ _ (legal_cold _ l.ge) (Bf.size Q hz) (Bf.base_free Q)
    Bf.slots Bf.slots_inj (Bf.unused Q)

omit [NeZero N] in
theorem Precise.tests (r : Precise M tag n N b δ ε Ψ) (l : Ready M tag b)
    (Bf : Buffers I k) (hz : δ*n ≤ Iᶜ.card) (hr : Routed tag ρ) :
    |actualTest M tag Bf N Ψ ρ - idealTest M tag (Bf.base_free Q) N Ψ ρ| ≤ k*ε := by
  rw [actualTest,idealTest,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => ε) ?_).trans_eq (by simp))
  intro j _
  rw [← mul_sub,abs_mul]
  have hi : |idleFee (ρ j)| ≤ 1 := by cases ρ j <;> simp [idleFee]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (r.test ρ j _ _
    (legal_cold _ l.ge) (Bf.size Q hz) (Bf.base_free Q) (Bf.new_free Q)
    Bf.slots Bf.slots_inj (Bf.unused Q) _ ((prototype_spec Bf hr).retained Q))

omit [NeZero N] in
theorem Precise.mean (r : Precise M tag n N b δ ε Ψ) (l : Ready M tag b)
    (Bf : Buffers I k) (hz : δ*n ≤ Iᶜ.card) (hα : |α₀| ≤ 1) :
    (joint (chance tag (grown I))).E (bill M tag Bf N Ψ α₀) ≤
      α₀ * (pinTotal M tag (cold Q k Bf.base) N +
        (joint (chance tag (grown I))).E (idealPay M tag (Bf.base_free Q) N)) -
        (joint (chance tag (grown I))).E (idealTest M tag (Bf.base_free Q) N Ψ) +
          (ε + k*ε) := by
  let P := joint (chance tag (grown I))
  have hv := (P.abs_bound (fun ρ => r.payment l Bf hz ρ))
  rw [Dist.sub] at hv
  have hx : α₀ * (P.E (actualPay M tag Bf N) - P.E (idealPay M tag (Bf.base_free Q) N)) ≤ ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα).trans hv
  have ht : |P.E (actualTest M tag Bf N Ψ) - P.E (idealTest M tag (Bf.base_free Q) N Ψ)| ≤ k*ε := by
    rw [← P.sub]
    refine (P.abs_le _).trans ((supported_le P (g := fun _ => k*ε) ?_).trans_eq (P.const _))
    exact fun _ hh => r.tests l Bf hz (chance_supported hh)
  unfold bill
  rw [Dist.sub,Dist.left,Dist.add,Dist.const]
  unfold P at hx ht
  linarith [(abs_le.mp ht).1]

end
end Sockets

