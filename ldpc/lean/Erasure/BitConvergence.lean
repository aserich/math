module
public import Erasure.BitFormula
public import Erasure.Observed
public import Erasure.Limit

@[expose] public section
namespace OnePool.Erasure.Binary
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {E : ℝ → ℝ} {a ε : ℝ}

/-- Select two fixed secants before taking the size limit. -/
theorem squeeze_support (F : ℕ → ℝ → ℝ) (D : ℕ → ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hl : ∀ t ∈ Probability, Tendsto (fun n => F n t) atTop (𝓝 (E t)))
    (hs : ∀ n t, t ∈ Probability → F n ε + (t-ε)*D n ≤ F n t)
    (hd : HasDerivAt E a ε) : Tendsto D atTop (𝓝 a) := by
  have hh := hasDerivAt_iff_tendsto_slope.mp hd
  have hp := Set.Ioo_subset_Icc_self he
  have hu : ∀ᶠ t in 𝓝 ε, t ∈ Probability := Icc_mem_nhds he.1 he.2
  have ht (t) (h : t ∈ Probability) :
      Tendsto (fun n => slope (F n) ε t) atTop (𝓝 (slope E ε t)) := by
    simp only [slope_def_field]
    exact ((hl _ h).sub (hl _ hp)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro l h
    obtain ⟨t,⟨hlt,ho⟩,hp'⟩ := (((hh.mono_left (nhdsLT_le_nhdsNE ε)).eventually_const_lt h).and
      (show ∀ᶠ t in 𝓝[<] ε, t < ε from self_mem_nhdsWithin) |>.and
        (hu.filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [(ht t hp').eventually_const_lt hlt] with n hn
    refine hn.trans_le ?_
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr ho)]
    linarith [hs n t hp']
  intro l h
  obtain ⟨t,⟨hlt,ho⟩,hp'⟩ := (((hh.mono_left (nhdsGT_le_nhdsNE ε)).eventually_lt_const h).and
    (show ∀ᶠ t in 𝓝[>] ε, ε < t from self_mem_nhdsWithin) |>.and
      (hu.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [(ht t hp').eventually_lt_const hlt] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr ho)]
  linarith [hs n t hp']

/-- Arbitrary code lengths and distributions on binary linear codes,
all chosen independently of the erasure probability. -/
theorem limit_at {I A : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, Fintype (A n)] (p : ∀ n, Selection.Dist (A n)) (C : ∀ n, A n → Code (I n))
    (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hl : ∀ t ∈ Probability, Tendsto (fun n => curve (p n) (C n) t) atTop (𝓝 (E t)))
    (hd : HasDerivAt E a ε) :
    Tendsto (fun n => bit (p n) (C n) ε) atTop (𝓝 (ε*a/2)) := by
  have hp := Set.Ioo_subset_Icc_self he
  simp_rw [bit_derivative _ _ hp]
  exact ((squeeze_support (fun n => curve (p n) (C n)) _ he hl
    (fun n _ => support (p n) (C n) hp) hd).const_mul ε).div_const _

variable {d m k : ℕ} [NeZero d] [NeZero k] (v : Fin k → Fin d) (w : Fin k → Fin m)

def slopeAt (x : ℝ) := (∑ i, missed w x ^ count v i)/(d:ℝ)

omit [NeZero d] [NeZero k] in
theorem scalar_slope (x : ℝ) :
    HasDerivAt (fun t => scalar v w (fun _ => t) x) (slopeAt v w x) ε := by
  exact ((HasDerivAt.fun_sum (u:=univ) (A:=fun i t => t * missed w x ^ count v i)
    (A':=fun i => missed w x ^ count v i) (fun i _ =>
      by simpa using (hasDerivAt_id' ε).mul_const (missed w x ^ count v i))).sub_const _).div_const _

/-- At every differentiability point, every scalar maximizer gives
the same limit for the MAP bit error. -/
theorem optimal_bit_limit (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hl : ∀ t (h : t ∈ Probability), Tendsto (bySize v w h) atTop (𝓝 (E t)))
    (hd : DifferentiableAt ℝ E ε)
    {x} (hx : x ∈ Probability)
    (hm : ∀ z ∈ Probability, scalar v w (fun _ => ε) z ≤ scalar v w (fun _ => ε) x) :
    Tendsto (bitError v w (Set.Ioo_subset_Icc_self he)) atTop (𝓝 (ε*slopeAt v w x/2)) := by
  have sel (t) (h : t ∈ Probability) :
      ∃ z ∈ Probability, E t = scalar v w (fun _ => t) z ∧
        ∀ u ∈ Probability, scalar v w (fun _ => t) u ≤ E t := by
    obtain ⟨z,hz,hmax,ht⟩ := erasure v w (ε:=fun _ => t) (fun _ => h)
    have hh := (hl t h).congr' (.of_forall fun n => by_size v w h n)
    have hu := tendsto_nhds_unique hh ht
    exact ⟨z,hz,hu,fun _ hu' => (hmax _ hu').trans_eq hu.symm⟩
  have hp := Set.Ioo_subset_Icc_self he
  obtain ⟨z,hz,hz',hb⟩ := sel ε hp
  have ha := Codes.Envelope.touch hd.hasDerivAt (scalar_slope v w x)
    (le_antisymm (hz'.trans_le (hm z hz)) (hb x hx)) (by
      filter_upwards [Icc_mem_nhds he.1 he.2] with t ht
      exact (sel t ht).choose_spec.2.2 x hx)
  let F (n : ℕ) (t : ℝ) := if h : t ∈ Probability then bySize v w h n else 0
  have hs : Tendsto (marginal v w hp) atTop (𝓝 (deriv E ε)) := by
    apply squeeze_support F _ he _ _ hd.hasDerivAt
    · intro t h
      simpa only [F,dite_eq_left h] using hl t h
    intro n t h
    simp only [F,dite_eq_left hp,dite_eq_left h]
    rcases le_total ε t with hl'|hl'
    · linarith [(envelope v w hp h hl' n).1]
    linarith [(envelope v w h hp hl' n).2]
  rw [ha] at hs
  exact ((hs.const_mul ε).div_const 2).congr' (.of_forall fun n => (OnePool.Erasure.bayes v w hp n).symm)
end
end OnePool.Erasure.Binary
