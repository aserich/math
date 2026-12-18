module
public import Sockets.Robust

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {ε η : ℝ}

namespace Profile

def smooth (P : Profile Q Y d m k) (t : ℝ) : Profile Q Y d m k :=
  { P with obs := fun i => push (P.obs i) (blur t), fac := fun r => push (P.fac r) (blur t) }

omit [DecidableEq Y] in
theorem Good.smooth (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) : (P.smooth t).Good b := by
  refine ⟨l.ge,fun i => (l.obs i).softened ht,fun i => (l.fac i).softened ht,?_⟩
  intro i f g e
  apply l.loc i
  exact fun v hv => e _ fun x y h => congrArg (soft t) (hv x y h)

omit [DecidableEq Y] in
theorem Good.soft_local (l : P.Good b) (hs : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x ∈ Set.Icc 0 b, |phi (soft t x) - phi x| ≤ ε) :
    GainClose (testRow (P.smooth t).obs) (testRow P.obs) (d*ε) := by
  let he (i : Fin d) (x : Config Q d) := x i
  have ht := fun i => (l.obs i).toChan.soft_gain h
  have hb : ∀ i, Chan ((P.smooth t).obs i) b := by
    intro i
    exact (l.obs i).toChan.softened hs
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    GainClose.many (u := fun _ => ε) (fun i => (ht i).pullback (he i)) l.ge l.ge
      (fun i => (hb i).lift_map _) (fun i => (l.obs i).lift_map _)

omit [DecidableEq Y] in
theorem Good.soft_factor (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x ∈ Set.Icc 0 b, |phi (soft t x) - phi x| ≤ ε) :
    GainClose (stack (P.smooth t).fac) (stack P.fac) (m*ε) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    GainClose.many (u := fun _ => ε) (fun i => (l.fac i).toChan.soft_gain h) l.ge l.ge
      (fun i => ((l.smooth ht).fac i).toChan) (fun i => (l.fac i).toChan)

variable [NeZero d]

theorem Good.soft_bound (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε)
    (h : ∀ x ∈ Set.Icc 0 b, |phi (soft t x) - phi x| ≤ ε) (n : ℕ) :
    |(P.smooth t).perVariable n - P.perVariable n| ≤ ((d:ℝ)+m)/d*ε := by
  have s := (l.smooth ht).ready
  have hn := density_change (M := P.model) (l.soft_local ht h) (l.soft_factor ht h)
    l.ready.sound s.loc.toChan s.fac.toChan (by positivity) P.tag n
  rw [perVariable,perVariable,← sub_div,abs_div,abs_of_pos (cast_pos d)]
  refine (div_le_div_of_nonneg_right hn (cast_pos d).le).trans_eq ?_
  ring

theorem Good.uniform (l : P.Good b) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n,
      |(P.smooth t).perVariable n - P.perVariable n| ≤ ε := by
  have hd := cast_pos d
  have hp : 0 < ((d:ℝ)+m)/d := by positivity
  filter_upwards [near01,(soft_uniform b (div_pos he hp)).filter_mono nhdsWithin_le_nhds]
    with t ht hu n
  refine (l.soft_bound ⟨ht.1.le,ht.2⟩ (div_pos he hp) hu n).trans_eq ?_
  rw [mul_div_cancel₀ _ hp.ne']

/-- The selected values of the positive models converge, even through
    changes of maximizer. The estimate is uniform over all graph sizes. -/
theorem Good.zero_limit [Nonempty Q] (l : P.Good b) :
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, (P.smooth t).Optimizes 1 (C t) ∧
        Tendsto (P.smooth t).perVariable atTop (𝓝 (C t))) ∧
      Tendsto C (𝓝[>] 0) (𝓝 (C 0)) ∧ P.Optimizes 1 (C 0) := by
  have hz : P.smooth 0 = P := by
    have hu {X : Type} (L : Rate X) : push L (blur 0) = L := by
      have hh : blur (S := X) 0 = id := by ext x i;simp [blur,soft]
      rw [hh];rfl
    simp only [Profile.smooth,hu]
  have hh (t) : ∃ c, t ∈ Set.Icc (0:ℝ) 1 →
      (P.smooth t).Optimizes 1 c ∧ Tendsto (P.smooth t).perVariable atTop (𝓝 c) := by
    by_cases ht : t ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨C,hC,_,h⟩ := (l.smooth ht).formula
      exact ⟨C 1,fun _ => ⟨hC 1 ⟨zero_le_one,le_rfl⟩,h⟩⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose C hC using hh
  have hx := hC 0 ⟨le_rfl,zero_le_one⟩
  rw [hz] at hx
  refine ⟨C,hC,Metric.tendsto_nhds.mpr ?_,hx.1⟩
  intro ε he
  filter_upwards [near01,l.uniform (show 0 < ε/2 by positivity)] with t ht hu
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_of_tendsto
    (((hC t ⟨ht.1.le,ht.2⟩).2.sub hx.2).abs) (Eventually.of_forall hu)) (by linarith)

end Profile

end
end Sockets

