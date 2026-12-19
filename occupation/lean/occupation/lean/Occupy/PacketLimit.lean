module
public import Occupy.PacketBound

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}
variable (p : Paint n d m k w)

def packetError (d k q L : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℕ → ℕ → ℝ
  | 0,M => |(corr m M)^q - 1| + errorCount d k M L / (m:ℝ)
  | j+1,M => ceiling d k q L u * packetError d k q L u m j (M+2*L) +
    allowance d k M L u / m * |activity d k q L u|^j

theorem packetError_nn (d k q L : ℕ) (u : ℕ → ℝ) (m j M : ℕ) :
    0 ≤ packetError d k q L u m j M := by
  induction j generalizing M with
  | zero => rw [packetError]; positivity
  | succ j ih =>
    have := ih (M+2*L)
    have := ceiling_nn d k q L u
    have hg : 0 ≤ allowance d k M L u := sum_nonneg fun _ _ => by positivity
    rw [packetError]
    positivity

theorem packetError_limit (d k q L : ℕ) (u : ℕ → ℝ) (j M : ℕ) :
    Tendsto (fun m => packetError d k q L u m j M) atTop (𝓝 0) := by
  have he (x : ℝ) : Tendsto (fun m : ℕ => x / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  induction j generalizing M with
  | zero =>
    simpa [packetError] using ((((corr_limit M).pow q).sub_const 1).abs.add
      (he (errorCount d k M L)))
  | succ j ih =>
    simpa [packetError] using (((ih (M+2*L)).const_mul (ceiling d k q L u)).add
      ((he (allowance d k M L u)).mul_const (|activity d k q L u|^j)))

theorem Paint.ordered_gap (hk : 0 < k) (L : ℕ) (u : ℕ → ℝ) (j : ℕ)
    (ht : Thin T) (hv : Valid T p.f p.g) (hb : T.card ≤ M)
    (hm : 2*(M+2*L*(j+1)) ≤ m) :
    |p.ordered L u j T - (activity d k (Fintype.card C) L u)^j| ≤
      packetError d k (Fintype.card C) L u m j M := by
  let q := Fintype.card C
  induction j generalizing T M with
  | zero =>
    have h1 := p.ordered_lower L u hv hb (by simpa using hm)
    have h2 := (p.ordered_zero L u hv).2.trans (inflation_local hb
      (show M ≤ m by omega) p.lower)
    rw [packetError,pow_zero,abs_le]
    constructor
    · linarith only [h1,abs_nonneg ((corr m M)^q - 1)]
    · have he : 0 ≤ errorCount d k M L / (m:ℝ) := by positivity
      exact (sub_le_sub_right h2 1).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right he))
  | succ j ih =>
    let b := activity d k q L u
    let a := fun R : Pattern n d m k => u (spanLen R) * baseProb p.f R
    let E := packetError d k q L u m j (M+2*L)
    have he : 0 ≤ E := packetError_nn _ _ _ _ _ _ _ _
    rw [packetError,p.ordered_step L u j ht hv,pow_succ',← sub_add_sub_cancel _ ((∑ R ∈ p.ready L T, a R) * b^j)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [sum_mul,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.ready_abs T L u) he)
      rw [sum_mul]
      apply sum_le_sum
      intro R hr
      obtain ⟨hs,ha,hc⟩ := p.in_ready.mp hr
      change |a R * _ - a R * b^j| ≤ _
      rw [← mul_sub,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact ih (ht.join hs.1.thin ha) (ha.valid hv (hs.1.valid hc))
        ((card_union_le _ _).trans (Nat.add_le_add hb hs.card)) (by linarith)
    · change |(∑ R ∈ p.ready L T, a R) * b^j - b*b^j| ≤ _
      rw [← sub_mul,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_right (p.ready_gap hk hb L u) (by positivity)
end
end Occupy
