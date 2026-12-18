module
public import Selection.Statement

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

/- Auxiliary checks on the independent statement. Each series in the limit
   statement converges, including the continuous posterior tests. The total
   weights used for the change of law have reference expectation one. -/
namespace Statement
variable {X Q : Type} [Fintype X] [Fintype Q] {k : ℕ} {t : ℝ} {W : (Fin k → Q) → ℝ}

theorem draws_eq {Y : Type} (E : (Y → ℝ) → ℝ) (m : ℕ) (f : (Fin m → Y) → ℝ) :
    draws E m f = Selection.batch E m f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [draws, Selection.batch]; simp only [ih]

def converges (p : X → ℝ) (L : Intensity X) (F : (X → ℝ) → ℝ) :=
  Summable (fun m : ℕ => (draws L m fun w => F fun x =>
    p x * exp (L fun v => 1 - v x) * ∏ j, w j x) / (m.factorial : ℝ))

theorem check_series {L : Intensity X} {b : ℝ} (h : Valid L b) (p : Prob X) :
    converges p L info ∧ poisson p L (fun u => ∑ i, u i) = 1 ∧
    ∀ f : Prob X → ℝ, Continuous f → converges p L (test p f) := by
  unfold converges poisson
  simp only [draws_eq]
  exact ⟨h.series_sm growth_score (p.val * drift L),
    (h.observe_total p.val).trans (total_dist p),
    fun _ hf => h.series_sm (growth_weighted p hf) (p.val * drift L)⟩

theorem inbox_converges (p : Prob Q) (hW : ∀ z, 0 ≤ W z) (ht : 0 ≤ t) (μ : Law Q) :
    converges p (inbox W t μ) info ∧ poisson p (inbox W t μ) (fun u => ∑ i, u i) = 1 ∧
    ∀ f : Prob Q → ℝ, Continuous f → converges p (inbox W t μ) (test p f) := by
  obtain ⟨b,hb,h⟩ := finite_cap W hW
  unfold inbox
  simp only [draws_eq]
  exact check_series (messages_valid hb h ht μ) p

theorem graph_converges (p : Prob Q) (hW : ∀ z, 0 ≤ W z) (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    let L : Intensity (Fin n → Q) :=
      fun f => ((Fintype.card (Fin n):ℝ)*t / (Fintype.card (Fin n):ℝ)^k) *
        ∑ i : Fin k → Fin n, f fun z => W (z ∘ i)
    let w := fun z : Fin n → Q => ∏ i, p (z i)
    converges w L info ∧ poisson w L (fun u => ∑ i, u i) = 1 := by
  obtain ⟨b,hb,h⟩ := finite_cap W hW
  have ha := check_series (graph_valid (V := Fin n) hb h ht) (iid p n)
  exact ⟨ha.1,ha.2.1⟩

end Statement
end
end Selection

