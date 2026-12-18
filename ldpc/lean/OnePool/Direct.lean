import OnePool.RawLimit
import OnePool.Reflection
import OnePool.Affine
import OnePool.EntropyThreshold
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

namespace Repeated
variable {d m k n : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
  {Y : Type} [MeasurableSpace Y]
variable (U : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (U i x)]

theorem coarse_graph (r : ℕ) {ε : ℝ} (_he : 0 ≤ ε)
    (hr : ∀ i, GainClose (coarse U r i) (exactChannel U i) ε)
    (e : Design n (fun _ : Fin k => ())) :
    |Simple.onWire (design v w (coarse U r)).model e -
      Simple.onWire (design v w (exactChannel U)).model e| ≤ 2 * (n * (d*ε)) := by
  let L := coarse U r
  let Q := exactChannel U
  have hc : ∀ i, Chan (L i) 2 := fun i => (approx_ok U r _).toChan
  have hd : ∀ i, Chan (Q i) 2 := exact_chan U
  have hb : (1:ℝ) ≤ 2 := by norm_num
  have hL : GainClose (testRow L) (testRow Q) (d*ε) := by
    have hh := GainClose.many (u:=fun _ => ε)
      (fun i => (hr i).pullback (fun z : Config Bool d => z i)) hb hb
      (fun i => (hc i).lift_map _) (fun i => (hd i).lift_map _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  have ho : GainClose (rateObs v w L n) (rateObs v w Q n) (n*(d*ε)) := by
    have hh := GainClose.many (u:=fun _ => d*ε)
      (fun i => hL.pullback (fun z : Words n d => z i)) (one_le_pow₀ hb) (one_le_pow₀ hb)
      (fun i => (testRow_chan hb hc).lift_map _) (fun i => (testRow_chan hb hd).lift_map _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  have hg : GainClose (checks v w L e) (checks v w Q e) 0 :=
    fun p => by change |gain (checks v w L e) p - gain (checks v w L e) p| ≤ 0; simp
  have hl := rate_obs_ok v w L hc n
  have hq := rate_obs_ok v w Q hd n
  have hw := checks_ok v w L e
  have hz := checks_ok v w Q e
  exact (Compare.entropy_close (hl.both hw) (hq.both hz)
    (iid (design v w L).model.prior n) (ho.both hg hl hq hw hz)).trans_eq (by ring)

variable [NeZero k] [NeZero d]

theorem coset (hs : ∀ i, Sym (U i)) (e : Design n (fun _ : Fin k => ())) :
    let P := design v w (exactChannel U)
    Simple.onWire P.model e = givenWiring P e := by
  dsimp only
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε he
  let z := ε/(4 * (n*(d:ℝ)+1))
  have hz : 0 < z := by unfold z; positivity
  have hq : ∀ᶠ r in atTop, ∀ i, GainClose (approx U r i) (exactObs U i) z :=
    eventually_all.mpr fun i => gain_close (U i) hz
  obtain ⟨r,hr⟩ := hq.exists
  have ht := coarse_graph v w U r hz.le hr e
  rw [Simple.at_code (Coding.binary v w U hs r)] at ht
  have hw := (specified v w).per_matching U r hr e
  let P := design v w (coarse U r)
  let H := design v w (exactChannel U)
  change |givenWiring P e - givenWiring H e| ≤ 2*(n*(d*z)) at hw
  refine (dist_triangle _ (givenWiring P e) _).trans ?_
  rw [dist_comm,Real.dist_eq,Real.dist_eq]
  refine (add_le_add ht hw).trans ?_
  have eq : z*(4 * (n*(d:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,hz]

theorem divergence_identity (hs : ∀ i, Sym (U i)) (n : ℕ) [NeZero n] :
    let P := design v w (exactChannel U)
    Sockets.density P.model P.tag n = d * codeEntropy P n - shift m (exactChannel U) := by
  let P := design v w (exactChannel U)
  have he (e : Design n P.tag) : givenWiring P e =
      n*shift m (exactChannel U) + gain (network P.model (Sockets.full Bool k n) e)
        (iid P.model.prior n) :=
    (coset v w U hs e).symm.trans (accounting v w _ (exact_chan U) e)
  change Sockets.density P.model P.tag n = d * codeEntropy P n - _
  rw [codeEntropy,funext he,Selection.Dist.add,Selection.Dist.const]
  change ((wireLaw n P.tag).E (fun e => gain (network P.model (Sockets.full Bool k n) e)
      (iid P.model.prior n))) / n = _
  have hn := NeZero.pos n
  have hd := NeZero.pos d
  field_simp
  ring


theorem all_symmetric (hs : ∀ i, Sym (U i))
    (hj : ∃ r, 2 ≤ (atCheck w r).card)
    {x : Belief} (hx : SymmetricLaw x)
    (hm : ∀ y, SymmetricLaw y →
      paperJ v w (exactChannel U) y ≤ paperJ v w (exactChannel U) x) :
    (typed v w (exactChannel U)).step 1 (common k x) = common k x :=
  maximal_direction v w _ (exact_chan U) ((scheme v w).B_symmetric U hs) hj hx hm

theorem all_unary (L : Fin d → Rate Bool)
    (hw : ∀ r, (atCheck w r).card ≤ 1) (u z : Belief) :
    paperJ v w L u = paperJ v w L z ∧
    (typed v w L).step 1 (common k u) = (typed v w L).step 1 (common k z) ∧
    (typed v w L).step 1 (common k ((scheme v w).B L u)) =
      common k ((scheme v w).B L u) := by
  have h := (scheme v w).unary_exception L (fun r _ => Nat.sub_eq_zero_of_le (hw r))
  rw [J_units,J_units,(h u z).1,funext (update_eq v w L u),funext (update_eq v w L z),
    (h u z).2,fixed_iff]
  exact ⟨rfl,rfl,(h _ _).2⟩

/-- Reflection gives a symmetric maximizer. A check of degree at least two
uses the directional test, and the unary case takes the common update. -/
theorem chosen (hs : ∀ i, Sym (U i)) :
    let L := exactChannel U
    ∃ x, SymmetricLaw x ∧ (typed v w L).step 1 (common k x) = common k x ∧
       ∀ y, paperJ v w L y ≤ paperJ v w L x := by
  intro L
  obtain ⟨x,hx,hm⟩ := symmetric_best v w L (exact_chan U)
  by_cases hj : ∃ r, 2 ≤ (atCheck w r).card
  · exact ⟨x,hx,all_symmetric v w U hs hj hx (fun y _ => hm y),hm⟩
  push Not at hj
  let y := (scheme v w).B L x
  have hc := all_unary v w L (fun r => by have := hj r; omega)
  exact ⟨y,(scheme v w).B_symmetric U hs x,(hc x y).2.2,fun u => (hc u y).1.le⟩

/-- Proposition 6, strengthened to convergence to the maximum. Divergence
is in bits per copy, including the cost of redundant checks, not per bit. -/
theorem direct_upper (hs : ∀ i, Sym (U i)) :
    let P := design v w (exactChannel U)
    ∃ x, (∀ y, paperJ v w (exactChannel U) y ≤ paperJ v w (exactChannel U) x) ∧
      Tendsto (fun n => Sockets.density P.model P.tag n / log 2)
        atTop (𝓝 (paperJ v w (exactChannel U) x)) := by
  obtain ⟨x,_,_,hm⟩ := chosen v w U hs
  have hl := direct_limit v w U hm
  refine ⟨x,hm,?_⟩
  simpa only [mul_div_cancel_right₀ _ (by positivity : log 2 ≠ 0)] using! (hl.div_const (log 2))

/-- The BMS formula by the one-pool sweep and direct insertion sum. -/
theorem direct_bms (hs : ∀ i, Sym (U i)) :
    let P := design v w (exactChannel U)
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / Real.log 2 ≤ functional P x / Real.log 2) ∧
      Tendsto (fun n => codeEntropy P n / Real.log 2) atTop (𝓝 (functional P x / Real.log 2)) := by
  intro P
  let L := exactChannel U
  have hd : 0 < (d:ℝ) := cast_pos _
  have eq (x) : (d:ℝ) * (functional P x / log 2) = shift m L / log 2 + paperJ v w L x :=
    affine v w L (exact_chan U) x
  obtain ⟨x,hx,hf,hm⟩ := chosen v w U hs
  refine ⟨x,hx,hf,fun y => ?_,?_⟩
  · rw [← mul_le_mul_iff_right₀ hd,eq,eq,add_le_add_iff_left]
    exact hm y
  · have hl := (direct_limit v w U hm).div_const (log 2)
    rw [mul_div_cancel_right₀ _ (by positivity : log 2 ≠ 0)] at hl
    have hu := (hl.const_add (shift m L / log 2)).div_const (d:ℝ)
    rw [← eq x,mul_div_cancel_left₀ _ hd.ne'] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    change (shift m L / log 2 + Sockets.density P.model P.tag n / log 2) / d =
      codeEntropy P n / log 2
    rw [show Sockets.density P.model P.tag n = d * codeEntropy P n - shift m L from
      divergence_identity v w U hs n]
    field_simp
    ring

theorem direct_gaussian (a : Fin d → ℝ) (σ2 : Fin d → NNReal) :
    let P := design v w (exactChannel (fun i => awgn (a i) (σ2 i)))
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / Real.log 2 ≤ functional P x / Real.log 2) ∧
      Tendsto (fun n => codeEntropy P n / Real.log 2) atTop (𝓝 (functional P x / Real.log 2)) :=
  direct_bms v w _ (fun i => gaussian_sym (a i) (σ2 i))
end Repeated
end Codes.Density
