module
public import Sockets.Regroup

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [NeZero n]

variable [Fintype Q] {μ : Fin k → Trial Q}

omit [DecidableEq Y] in
theorem test_only (he : liveSet A = ∅) (M : Model S Q k)
    (μ : Fin k → Trial Q) (i : Fin k) (f : (Q → ℝ) → ℝ) :
    sent M (schedule A) μ i f = (uni n).E fun r => (A r).test i f := by
  have ht : (schedule A).time = 0 := by simp [schedule,he]
  simp only [sent,ht,zero_smul,add_zero,schedule_apply,
    fun r => (A r).inactive (no_live he r)]
  change _ = (Dist.uniform (Fin n)).E _
  rw [Dist.uniform_E,Fintype.card_fin]

theorem Ready.only_tests (l : Ready M tag b) (he : liveSet A = ∅)
    (μ : Fin k → Trial Q) (i : Fin k) :
    receive M (schedule A) μ i = pick (randomSlot n tag i) (receivedTest M A i) := by
  ext f
  simp only [receive,deliver,l.routing,pull_apply,route,test_only he,pick,
    randomSlot_E,receivedTest]
  exact (routes tag i).swap (uni n) (fun j r => (A r).test j fun v => f (v ∘ M.port i))

theorem Ready.base_J (l : Ready M tag b) (v : Legal A b) (he : liveSet A = ∅)
    (μ : Fin k → Trial Q) :
    J M (schedule A) μ = (joint (randomSlot n tag)).E (siteGain M A) := by
  have ht : (schedule A).time = 0 := by simp [schedule,he]
  rw [J,ht,mul_zero,zero_mul,sub_zero]
  change single M.prior M.localObs (receive M (schedule A) μ) = _
  rw [funext (l.only_tests he μ)]
  exact mix_gain _ (fun i j => (recv_block M v i j).atom) l.loc.atom _

theorem Ready.base_site (l : Ready M tag b) (v : Legal A b) (he : liveSet A = ∅)
    (μ : Fin k → Trial Q) (r : Fin n) (hC : 0 ≤ C)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) (roof k b), phi x ≤ C) :
    |(wireLaw n tag).E (fun e => siteGain M A fun i => e⁻¹.val (r,i)) -
      J M (schedule A) μ| ≤ 2*C * (k * (k * (n:ℝ)⁻¹)) := by
  rw [l.base_J v he]
  exact preimage_cost tag r hC (siteGain M A) fun w => by
    unfold siteGain
    rw [abs_of_nonneg ((l.local_block v w).gain_nn _)]
    exact (l.local_block v w).gain_le hc _

theorem Ready.base_sum (l : Ready M tag b) (v : Legal A b) (he : liveSet A = ∅)
    (μ : Fin k → Trial Q) (hC : 0 ≤ C)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) (roof k b), phi x ≤ C)
    (hs : 2*C * (k * (k * (n:ℝ)⁻¹)) ≤ ε) :
    n * J M (schedule A) μ ≤ totalGain M tag A + n*ε := by
  have hh (r : Fin n) := (abs_le.mp ((l.base_site v he μ r hC hc).trans hs)).1
  have hz := sum_le_sum (s := univ) (fun r _ => hh r)
  rw [sum_sub_distrib,← Dist.sum (wireLaw n tag) univ
    (fun e r => siteGain M A fun i => e⁻¹.val (r,i))] at hz
  simp only [← l.base_gain v he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
  unfold totalGain
  linarith

variable [Nonempty S] [NeZero N]

omit [Fintype Q] in
theorem Ready.total_pin (l : Ready M tag b) (v : Legal A b) (N : ℕ) [NeZero N] :
    totalGain M tag A ≤ pinTotal M tag A N := by
  rw [← grid_const N (totalGain M tag A)]
  exact grid_le fun j _ => (wireLaw n tag).mono fun e =>
    (l.net v e).adds (l.pin.repeatN j).toChan _

omit [NeZero n] [NeZero N] in
theorem Ready.base (l : Ready M tag b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N],
      ∀ A : Sheet Q k n, Legal A b → liveSet A = ∅ → ∀ μ,
        n * J M (schedule A) μ ≤ pinTotal M tag A N + n*ε := by
  obtain ⟨C,hC,hc⟩ := phi_cap (roof k b)
  filter_upwards [reciprocal_small (2*C * (k*(k:ℝ))) he] with n hh _ N _ A v hz μ
  rw [mul_assoc (2*C),mul_assoc (k:ℝ)] at hh
  exact (l.base_sum v hz μ hC.le hc hh).trans (add_le_add (l.total_pin v N) le_rfl)

end
end Sockets

