module
public import Bethe.Sofic

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {T S : Tree} {d r s : ℕ} {P : Paint} {Q : Palette} {δ c W C : ℝ}

theorem Within.test_le (h : S.Within T P s δ) (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ a, |f a| ≤ C) : |S.test P s f - T.test P s f| ≤ δ * (C+1) := by
  have hc : 0 < C+1 := by positivity
  have hh (i : ℕ) : |f i/(C+1)| ≤ 1 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc];linarith only [hf i]
  have ha := h _ hh
  unfold test at *
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos hc,div_lt_iff₀ hc] at ha
  exact ha.le

theorem Within.apply (h : S.Within T P s δ) (hC : 0 ≤ C) (hr : r ≤ s)
    {H : Tree → Prop} (ht : H T) (hs : H S)
    (F : ∀ (T : Tree), H T → T.V → ℝ)
    (hb : ∀ T u v, |F T u v| ≤ C)
    (he : ∀ (T S : Tree) h h' v u, T.code P r v = S.code P r u → F T h v = F S h' u) :
    |(∫ v, F S hs v ∂S.μ) - ∫ v, F T ht v ∂T.μ| ≤ δ * (C+1) := by
  obtain ⟨f,hf,hh⟩ := represent (r:=s) (P:=P) H C hC F hb
    (fun _ _ _ _ _ _ h => he _ _ _ _ _ _ (code_mono h hr))
  simp only [hh];exact h.test_le hC f hf

theorem Exact.recolor (ht : T.Exact Q) (hs : S.Exact Q) (P : Paint) {v : T.V} {u : S.V}
    (h : T.code Q.toPaint r v = S.code Q.toPaint r u) :
    T.code P r v = S.code P r u := by
  induction r generalizing v u with
  | zero => exact congrArg number (Prod.ext (congrArg P.mark (ht.field_eq hs h)) (code_base h).2)
  | succ r ih =>
    obtain ⟨ha,e,he⟩ := code_step.mp h
    exact code_intro (ih ha) e (fun i => congrArg P.mark (ht.weight_eq hs (he i).1))
      (fun i => ih (he i).2)

theorem local_if_exact {U : ℕ → Tree} (ht : T.Exact Q) (hu : ∀ n, (U n).Exact Q)
    (hh : ∀ n, (U n).Within T Q.toPaint (n+1) (bias n)) (W : ℝ) : T.Local U W := by
  intro δ hδ
  obtain ⟨P,hP⟩ := fine_exists W hδ
  refine ⟨P,hP,?_⟩
  intro r f hf
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl : Tendsto (fun n => bias n * (1+1)) atTop (𝓝 0) := by simpa using bias_lim.mul_const (1+1)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hl
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [Real.dist_eq]
  exact (hh n).apply zero_le_one (hn.trans (Nat.le_succ n)) (H:=fun T => T.Exact Q)
    ht (hu n) (fun S _ v => f (S.code P r v)) (fun _ _ _ => hf _)
    (fun _ _ h k _ _ e => congrArg f (h.recolor k P e))

/-- The approximants may simultaneously be required to have large
girth, accurate pressure, and accurate values of *all* bounded tests
of the given radius. The test can be selected after seeing the graph. -/
theorem finite_test (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (ht : T.Exact Q)
    (h0 : Q.eval 0 = 0) (r R : ℕ) (hδ : 0 < δ) :
    ∃ (G : Graph) (M : Model G) (s : ℕ), M.c = c ∧ Copies M T ∧ G.bounded d ∧ G.Clean R ∧
      r ≤ s ∧ M.unroll.Within T Q.toPaint s δ ∧ |M.pressure - T.bethe c| < δ := by
  choose G M hM hC hD hG h using fun n => sofic hd hc Q.toPaint n n (bias_pos n)
  have he : TreeSequence M T c W := by
    refine ⟨hM,fun n => (hC n).marks hW,hW,?_,
      local_if_exact ht (fun n => (hC n).exact ht h0) h W⟩
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [((hG n).mono hn).none,zero_div]
  obtain ⟨n,⟨⟨hr,hR⟩,hb⟩,hp⟩ := ((((eventually_ge_atTop r).and
    (eventually_ge_atTop R)).and (bias_lim.eventually_lt_const hδ)).and
    (Metric.tendsto_nhds.mp he.limits.1 δ hδ)).exists
  exact ⟨G n,M n,n+1,hM n,hC n,hD n,(hG n).mono hR,hr.trans (Nat.le_succ _),
    fun f hf => (h n f hf).trans hb,by rwa [← Real.dist_eq]⟩

end
end Bethe.Tree
