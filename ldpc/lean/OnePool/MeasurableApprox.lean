import GeneralBMS
import SimpleCoding
import OnePool.FiniteProfiles
import OnePool.Envelope
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
variable {Y : Type} [MeasurableSpace Y]
variable (W : A → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

def approx (r : ℕ) (i : A) := finiteObs (W i) r
def exactObs (i : A) := Channel.full (W i)

omit [Fintype A] in
theorem approx_ok (r : ℕ) (i : A) : Block (approx W r i) 2 := by
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using! Channel.finite_block (W i) r

omit [Fintype A] in
theorem exact_ok (i : A) : Chan (exactObs W i) 2 := by
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using! full_chan (W i)

namespace Scheme
variable (P : Scheme A R)
theorem site_uniform (n : A → ℕ) {f : Bias → ℝ} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ i x,
    |av (out fair (approx W r i ⋆ₛ copies (P.feed x) (n i))) f -
     av (out fair (exactObs W i ⋆ₛ copies (P.feed x) (n i))) f| ≤ ε := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [posterior_test (W i) (one_le_pow₀ (n:=n i) (by norm_num : (1:ℝ) ≤ 2))
    fair hf he] with r hr
  exact fun x => hr _ (P.repeats x _)

theorem B_uniform {f : Bias → ℝ} (hf : Continuous f) :
    TendstoUniformly (fun r x => av (P.B (approx W r) x) f)
      (fun x => av (P.B (exactObs W) x) f) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [P.site_uniform W (fun a => P.v a - 1) hf (half_pos he)] with r hr
  intro x
  rw [dist_comm,Real.dist_eq,B,B,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf,← P.edge.sub]
  exact (P.edge.abs_bound fun i => hr i x).trans_lt (half_lt_self he)

theorem uniform_value :
    TendstoUniformly (fun r => P.bethe (approx W r)) (P.bethe (exactObs W)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [P.site_uniform W P.v entropy_ct (half_pos he)] with r hr
  intro x
  rw [dist_comm,Real.dist_eq,bethe,bethe,add_sub_add_right_eq_sub,sites,sites,← P.α.sub]
  exact (P.α.abs_bound fun i => hr i x).trans_lt (half_lt_self he)

theorem B_symmetric (hs : ∀ i, Sym (W i)) (x : Belief) :
    SymmetricLaw (P.B (exactObs W) x) := by
  intro f hf
  exact tendsto_nhds_unique_of_eventuallyEq
    ((P.B_uniform W (hf.comp (permute_ct _))).tendsto_at x)
    ((P.B_uniform W hf).tendsto_at x)
    (Eventually.of_forall fun r => P.B_symm (approx W r)
      (fun i => (approx_ok W r i).toChan) (fun i => invariant _ (hs i) r) x f hf)

/-- Proposition 7 for measurable output BMS channels. -/
theorem fixed_optimum (hs : ∀ i, Sym (W i)) (hj : ∃ r, 0 < P.ρ r ∧ 0 < P.j r)
    {u : Belief} (hu : SymmetricLaw u)
    (hm : ∀ w, SymmetricLaw w → P.bethe (exactObs W) w ≤ P.bethe (exactObs W) u) :
    P.B (exactObs W) u = u := by
  refine P.symmetric_maximizer (exactObs W) (exact_ok W) hj hu (P.B_symmetric W hs u)
    (fun w hw => ?_)
  simpa only [P.variation _ (exact_ok W),add_le_add_iff_left] using hm w hw
end Scheme

namespace Lists
variable (D : Lists V K)

omit [Fintype A] [Fintype R] in
theorem per_matching (r : ℕ) {ε : ℝ} (hr : ∀ i, GainClose (approx W r i) (exactObs W i) ε)
    {s : ℕ} (e : Design s (fun _ : Fin D.k => ())) :
    |givenWiring (D.profile (approx W r)) e - givenWiring (D.profile (exactObs W)) e| ≤
      2*(s*(D.d*ε)) := by
  let P := D.profile (approx W r)
  let Q := D.profile (exactObs W)
  have hc : ∀ i, Chan (P.obs i) 2 := fun i => (approx_ok W r _).toChan
  have hd : ∀ i, Chan (Q.obs i) 2 := fun i => exact_ok W _
  have hb : (1:ℝ) ≤ 2 := by norm_num
  have hL : GainClose P.model.localObs Q.model.localObs (D.d*ε) := by
    have hh := GainClose.many (u:=fun _ => ε)
      (fun i => (hr (D.a i)).pullback (fun z : Config Bool D.d => z i)) hb hb
      (fun i => (hc i).lift_map _) (fun i => (hd i).lift_map _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  have hp (i : Fin s) : Chan (observed P.model i) (2^D.d) :=
    (testRow_chan hb hc).lift_map (fun z : Words s D.d => z i)
  have hq (i : Fin s) : Chan (observed Q.model i) (2^D.d) :=
    (testRow_chan hb hd).lift_map (fun z : Words s D.d => z i)
  have ho : GainClose (stack (observed (n:=s) P.model)) (stack (observed Q.model))
      (s*(D.d*ε)) := by
    have hh := GainClose.many (u:=fun _ => D.d*ε)
      (fun i => hL.pullback (fun z : Words s D.d => z i)) (one_le_pow₀ hb) (one_le_pow₀ hb) hp hq
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  exact Compare.entropy_close (stack_chan (one_le_pow₀ hb) hp) (stack_chan (one_le_pow₀ hb) hq)
    (lottery (code_nonempty P e)) ho

def conditioned (L : A → Rate Bool) (n : ℕ) :=
  Simple.average (Simple.simple (fun _ : Fin D.k => ()) D.v D.w n)
    (givenWiring (D.profile L)) / n / D.d


omit [Fintype A] [Fintype R] in
theorem cost_bound (s : ℕ) {ε : ℝ} (he : 0 < ε) (r : ℕ)
    (hr : ∀ i, GainClose (approx W r i) (exactObs W i) (ε/2)) :
    |codeEntropy (D.profile (approx W r)) s - codeEntropy (D.profile (exactObs W)) s| ≤ ε ∧
    |D.conditioned (approx W r) s - D.conditioned (exactObs W) s| ≤ ε := by
  by_cases hn : s = 0
  · simp [hn,codeEntropy,conditioned,he.le]
  have hs : (0:ℝ) < s := by positivity
  have hd : (0:ℝ) < D.d := by exact_mod_cast NeZero.pos _
  let T := fun _ : Fin D.k => ()
  let f := fun e : Design s T =>
    givenWiring (D.profile (approx W r)) e - givenWiring (D.profile (exactObs W)) e
  have hf (e) : |f e| ≤ 2*(s*(D.d*(ε/2))) := D.per_matching W r hr e
  constructor
  · change |(wireLaw s T).E (givenWiring (D.profile (approx W r))) / s / D.d -
      (wireLaw s T).E (givenWiring (D.profile (exactObs W))) / s / D.d| ≤ _
    rw [← sub_div,← sub_div,← Selection.Dist.sub,abs_div,abs_div,abs_of_pos hd,abs_of_pos hs,
      div_le_iff₀ hd,div_le_iff₀ hs]
    exact ((wireLaw s T).abs_bound hf).trans_eq (by ring)
  · let G := Simple.simple T D.v D.w s
    unfold conditioned Simple.average
    rw [← sub_div,← sub_div,← sub_div,← sum_sub_distrib,abs_div,abs_div,abs_div,abs_of_pos hd,
      abs_of_pos hs,div_le_iff₀ hd,div_le_iff₀ hs]
    change |∑ e ∈ G, f e| / |(G.card:ℝ)| ≤ _
    by_cases hz : G.card = 0
    · simp [hz]; positivity
    rw [abs_of_pos (by positivity : 0 < (G.card:ℝ)), div_le_iff₀ (by positivity)]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e _ => hf e)).trans_eq (by
      rw [sum_const,nsmul_eq_mul]; ring))
end Lists

omit [Fintype R] in
theorem match_uniform (D : ℕ → Lists V K) (s : ℕ → ℕ) :
    TendstoUniformly (fun r n => codeEntropy ((D n).profile (approx W r)) (s n))
      (fun n => codeEntropy ((D n).profile (exactObs W)) (s n)) atTop ∧
    TendstoUniformly (fun r n => (D n).conditioned (approx W r) (s n))
      (fun n => (D n).conditioned (exactObs W) (s n)) atTop := by
  have hh {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ r in atTop, ∀ i, GainClose (approx W r i) (exactObs W i) (ε/2/2) :=
    eventually_all.mpr fun i => gain_close (W i) (by positivity)
  constructor
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    filter_upwards [hh he] with r hr
    intro n
    rw [dist_comm,Real.dist_eq]
    exact ((D n).cost_bound W (s n) (half_pos he) r hr).1.trans_lt (half_lt_self he)
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    filter_upwards [hh he] with r hr
    intro n
    rw [dist_comm,Real.dist_eq]
    exact ((D n).cost_bound W (s n) (half_pos he) r hr).2.trans_lt (half_lt_self he)

end Codes.Density
