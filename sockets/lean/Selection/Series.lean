module
public import Selection.Steps

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

theorem exp_series (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Interchange for a continuous sum with a summable uniform majorant on
    the support only. The summands need not be globally bounded. -/
theorem Supports.tsum {X : Type} [TopologicalSpace X] {E : Eval X} {T : Set X}
    (p : Supports E T) (r : Rules E) {w : ℕ → X → ℝ} {B : ℕ → ℝ}
    (hc : ∀ n, Continuous (w n)) (ht : Continuous fun x => ∑' n, w n x)
    (hs : Summable B) (h : ∀ n, ∀ x ∈ T, |w n x| ≤ B n) :
    E (fun x => ∑' n, w n x) = ∑' n, E (w n) := by
  have hu := tendstoUniformlyOn_tsum hs (s := T) (f := w) fun n x hx =>
    (Real.norm_eq_abs _).trans_le (h n x hx)
  symm
  apply HasSum.tsum_eq
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  have hm := p.mass_nn
  have hp : 0 < mass E + 1 := by positivity
  let δ := ε / (mass E + 1)
  have hd : 0 < δ := div_pos he hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hd] with s hs'
  have hw : Continuous (fun x => ∑ n ∈ s, w n x) :=
    continuous_finsetSum s fun n _ => hc n
  rw [Real.dist_eq,← r.sum s (f := w) (fun n _ => hc n),← r.sub hw ht]
  have hb : δ * mass E < ε := by
    have heq : δ * (mass E + 1) = ε := div_mul_cancel₀ _ hp.ne'
    nlinarith
  refine lt_of_le_of_lt (p.bound r (hw.sub ht) fun x hx => ?_) hb
  simpa only [Pi.sub_apply, Real.dist_eq, abs_sub_comm] using (hs' x hx).le

def series (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) (n : ℕ) :=
  steps L n f u / n.factorial

def evolve (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) := ∑' n, series L f u n

theorem Regular.series_ct (r : Regular L) (n : ℕ) (hf : Continuous f) :
    Continuous fun u => series L f u n :=
  (r.steps_ct n hf).div_const _

variable [Fintype S] {C U M : ℝ}

theorem Valid.series_bound (r : Valid L b) (n : ℕ) (hf : Continuous f)
    (h : Quad f C) (hU : 1 ≤ U) (hu : vol u ≤ U) :
    |series L f u n| ≤ C * U^2 * ((b^2 * mass L)^n / n.factorial) := by
  rw [series,abs_div,abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (r.steps_bound n hf h hU hu) (by positivity)

theorem Valid.series_sm (r : Valid L b) (hf : Growth f) (u : S → ℝ) :
    Summable (series L f u) := by
  obtain ⟨C,_,h⟩ := hf.quad
  exact Summable.of_norm_bounded
    ((exp_series (b^2 * mass L)).summable.mul_left (C * max 1 (vol u)^2)) fun n =>
      (Real.norm_eq_abs _).trans_le
        (r.series_bound n hf.ct h (le_max_left _ _) (le_max_right _ _))

theorem Varies.evolve_ct {Z : Type} [TopologicalSpace Z] {G : Z → Rate S}
    (r : Varies G) (s : ∀ z, Valid (G z) b) {p : Z → S → ℝ} (hp : Continuous p)
    (hf : Growth f) : Continuous fun z => evolve (G z) f (p z) := by
  have hc (n : ℕ) : Continuous fun z => series (G z) f (p z) n :=
    (Varies.steps_ct @r n hp hf.ct).div_const _
  have hm : Continuous (fun z => mass (G z)) := Varies.ct @r continuous_const
  have hv := vol_ct.comp hp
  obtain ⟨C,hC,h⟩ := hf.quad
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let U := vol (p z) + 1
  let M := mass (G z) + 1
  let T := {y | vol (p y) ≤ U} ∩ {y | mass (G y) ≤ M}
  have hU : 1 ≤ U := le_add_of_nonneg_left (vol_nn _)
  have ht : T ∈ 𝓝 z := by
    apply inter_mem
    · exact hv.continuousAt.eventually (ge_mem_nhds (show vol (p z) < U by unfold U; linarith))
    · exact hm.continuousAt.eventually (ge_mem_nhds (show mass (G z) < M by unfold M; linarith))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f := fun n y => series (G y) f (p y) n) (fun n => (hc n).continuousOn)
    ((exp_series (b^2 * M)).summable.mul_left (C * U^2)) ?_) ht
  intro n y hy
  rw [Real.norm_eq_abs]
  refine ((s y).series_bound n hf.ct h hU hy.1).trans ?_
  have hn := (s y).mass_nn
  have hl : mass (G y) ≤ M := hy.2
  gcongr

theorem Valid.evolve_ct (r : Valid L b) (hf : Growth f) :
    Continuous (evolve L f) :=
  Varies.evolve_ct (G := fun _ : S → ℝ => L) (p := id)
    r.fixed (fun _ => r) continuous_id hf

theorem Valid.evolve_bound (r : Valid L b) (hf : Growth f) (h : Quad f C)
    (hU : 1 ≤ U) (hu : vol u ≤ U) :
    |evolve L f u| ≤ C * U^2 * exp (b^2 * mass L) := by
  have hs := (r.series_sm hf u).norm
  rw [evolve,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto_of_tendsto
    hs.hasSum ((exp_series (b^2 * mass L)).mul_left (C * U^2))
    (Eventually.of_forall fun s => sum_le_sum fun n _ =>
      (Real.norm_eq_abs _).trans_le (r.series_bound n hf.ct h hU hu)))

theorem Valid.evolve_growth (r : Valid L b) (hf : Growth f) :
    Growth (evolve L f) := by
  obtain ⟨C,hC,h⟩ := hf.quad
  refine ⟨r.evolve_ct hf,C * exp (b^2 * mass L),by positivity,?_⟩
  intro U hU u hu
  exact (r.evolve_bound hf h hU hu).trans_eq (by ring)

end
end Selection

