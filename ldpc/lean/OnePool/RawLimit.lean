import OnePool.DirectLists
import OnePool.MeasurableApprox
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

namespace Repeated
variable {d m k n : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
  {Y : Type} [MeasurableSpace Y]
variable (U : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (U i x)]

/-- Control the increment of the graph divergence, before converting
back to the entropy of a codeword. The bound is uniform in the size. -/
theorem finite_comparison (r : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hr : ∀ i, GainClose (coarse U r i) (exactChannel U i) ε) (n : ℕ) :
    let P := typed v w (coarse U r)
    let Q := typed v w (exactChannel U)
    |Sockets.density P.model P.tag n - Sockets.density Q.model Q.tag n| ≤ d*ε := by
  intro P Q
  let L := coarse U r
  let R := exactChannel U
  have hc : ∀ i, Chan (L i) 2 := fun i => (approx_ok U r _).toChan
  have hd : ∀ i, Chan (R i) 2 := exact_chan U
  have hb : (1:ℝ) ≤ 2 := by norm_num
  have hL : GainClose (testRow L) (testRow R) (d*ε) := by
    have hh := GainClose.many (u:=fun _ => ε)
      (fun i => (hr i).pullback (fun z : Config Bool d => z i)) hb hb
      (fun i => (hc i).lift_map _) (fun i => (hd i).lift_map _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  have ho : GainClose (rateObs v w L n) (rateObs v w R n) (n*(d*ε)) := by
    have hh := GainClose.many (u:=fun _ => d*ε)
      (fun i => hL.pullback (fun z : Words n d => z i)) (one_le_pow₀ hb) (one_le_pow₀ hb)
      (fun i => (testRow_chan hb hc).lift_map _) (fun i => (testRow_chan hb hd).lift_map _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  have hw (e : Design n P.tag) :
      |gain (net v w L e) (iid P.model.prior n) - gain (net v w R e) (iid P.model.prior n)| ≤
        n*(d*ε) := by
    have hg : GainClose (checks v w L e) (checks v w R e) 0 :=
      fun p => by change |gain (checks v w L e) p - gain (checks v w L e) p| ≤ 0; simp
    exact (ho.both hg (rate_obs_ok v w L hc n) (rate_obs_ok v w R hd n)
      (checks_ok v w L e) (checks_ok v w R e) _).trans_eq (add_zero _)
  have hh := (wireLaw n P.tag).abs_bound hw
  rw [Selection.Dist.sub] at hh
  rw [Sockets.density,Sockets.density,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,div_zero];positivity
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (hh.trans_eq (mul_comm _ _))

variable [NeZero k] [NeZero d]

theorem uniform_trial (r : ℕ) {ε : ℝ}
    (hr : ∀ i, GainClose (coarse U r i) (exactChannel U i) ε) (x : Belief) :
    |paperJ v w (coarse U r) x * log 2 - paperJ v w (exactChannel U) x * log 2| ≤ d*ε := by
  let P := scheme v w
  have hd : ∀ i, Chan (coarse U r i) 2 := fun i => (approx_ok U r _).toChan
  have hh (i : Fin d) :
      |gain (P.root (coarse U r) x i) fair - gain (P.root (exactChannel U) x i) fair| ≤ ε := by
    have ht : GainClose (copies (P.feed x) (P.v i)) (copies (P.feed x) (P.v i)) 0 :=
      fun _ => by simp
    exact ((hr i).both ht (hd i) (exact_chan U i) (P.repeats x _) (P.repeats x _) fair).trans_eq
      (add_zero ε)
  have h := P.α.abs_bound hh
  rw [Selection.Dist.sub] at h
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  rw [paperJ,paperJ,div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne',
    sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)


/-- Both direct comparisons survive quantization with the same resolution
for all graph sizes and all candidate laws. -/
theorem direct_limit {x : Belief}
    (hm : ∀ y, paperJ v w (exactChannel U) y ≤ paperJ v w (exactChannel U) x) :
    let P := typed v w (exactChannel U)
    Tendsto (Sockets.density P.model P.tag) atTop
      (𝓝 (paperJ v w (exactChannel U) x * log 2)) := by
  intro P
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (4*d)
  have hd : 0 < (d:ℝ) := cast_pos _
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : d * δ = ε/4 := by unfold δ;field_simp
  have hs : ∀ᶠ r in atTop, ∀ i, GainClose (coarse U r i) (exactChannel U i) δ :=
    eventually_all.mpr fun i => gain_close (U i) hδ
  obtain ⟨r,hr⟩ := hs.exists
  have hc := uniform_trial v w U r hr
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hu (y : Belief) :
      paperJ v w (coarse U r) y ≤ paperJ v w (exactChannel U) x + d*δ / log 2 := by
    apply le_of_mul_le_mul_right _ hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne']
    linarith only [(abs_le.mp (hc y)).2,mul_le_mul_of_nonneg_right (hm y) hl.le]
  have hε : 0 < ε/4 := by positivity
  filter_upwards [sweep_lower v w _ (finite_good v w U r) x hε,
    sweep_upper v w _ (finite_good v w U r) hu hε] with n hn hn'
  rw [add_mul,div_mul_cancel₀ _ hl.ne'] at hn'
  have hg := abs_le.mp (finite_comparison v w U r hδ.le hr n)
  have hx := abs_le.mp (hc x)
  rw [Real.dist_eq,abs_lt]
  unfold P
  constructor <;> linarith only [hn,hn',hg.1,hg.2,hx.1,he,ha]

end Repeated
end Codes.Density
