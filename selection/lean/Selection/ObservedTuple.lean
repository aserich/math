module
public import Selection.Independence

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k n : ℕ} {u : Fin k → Dist Q} {μ : Fin k → Trial Q}
  {W : (Fin k → Q) → ℝ} {a s t b : ℝ} {p : Dist Q} {ν : Trial Q}

theorem iid_refresh (p : Dist Q) (i : Fin n) (f : Config Q n → ℝ) :
    (iid p n).E (fun z => p.E fun x => f (Function.update z i x)) = (iid p n).E f := by
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  have hc : Continuous f := continuous_of_discreteTopology
  simpa only [batch_finite] using! p.E_mean.resample hc i

variable [NeZero n]

def tupleMean (p : Dist Q) (n : ℕ) [NeZero n] (W : Config Q k → ℝ) :=
  (iid p n).E (fun z => (tuples n k).E (fun w => W (z ∘ w)))

theorem first_replace (p : Dist Q) (i : Fin n) {F : Config Q (k+1) → ℝ}
    (h : ∀ z, F z ∈ Set.Icc 0 b) :
    |(iid p n).E (fun z => (tuples n k).E (fun w => F (Fin.cons (z i) (z ∘ w)))) -
      p.E (fun x => tupleMean p n (fun y : Config Q k => F (Fin.cons x y)))| ≤
      k * (b / n) := by
  rw [← iid_refresh p i (fun z => (tuples n k).E (fun w => F (Fin.cons (z i) (z ∘ w))))]
  simp only [Function.update_self]
  rw [Dist.swap (iid p n) p (fun z x => (tuples n k).E
    (fun w => F (Fin.cons x (Function.update z i x ∘ w)))),← p.sub]
  apply p.abs_bound
  intro x
  unfold tupleMean
  rw [← Dist.sub]
  apply Dist.abs_bound
  intro z
  rw [← Dist.sub]
  refine ((tuples n k).abs_le _).trans ?_
  rw [← uni_hits i k b]
  refine (tuples n k).mono fun w => ?_
  rw [abs_sub_comm]
  exact tuple_change (W := fun y : Config Q k => F (Fin.cons x y))
    (fun _ => h _) z i x w

/-- Repeated labels have the correct joint law up to the exact union bound
    for a collision. Resample one label at each induction step. -/
theorem tuple_error (p : Dist Q) (n : ℕ) [NeZero n] (h : ∀ z, W z ∈ Set.Icc 0 b) :
    |tupleMean p n W - (iid p k).E W| ≤ (k:ℝ) * (k-1) / 2 * (b/n) := by
  induction k with
  | zero =>
    have he (z : Config Q n) (w : Fin 0 → Fin n) : W (z ∘ w) = W Fin.elim0 :=
      congrArg W (Subsingleton.elim _ _)
    simp [tupleMean,he,iid_zero]
  | succ k ih =>
    let f := fun x (y : Config Q k) => W (Fin.cons x y)
    let R := p.E fun x => tupleMean p n (f x)
    have hc : |tupleMean p n W - R| ≤ k * (b/n) := by
      have hh (z : Config Q n) (i : Fin n) (w : Fin k → Fin n) :
          W (z ∘ (Fin.cons i w : Config (Fin n) (k+1))) = W (Fin.cons (z i) (z ∘ w)) := by
        apply congrArg W
        funext j
        cases j using Fin.cases <;> simp
      simp only [tupleMean,tuples_succ,hh]
      rw [Dist.swap (iid p n) (uni n) (fun z i =>
        (tuples n k).E fun w => W (Fin.cons (z i) (z ∘ w)))]
      have hx := (uni n).abs_bound (f := fun i =>
        (iid p n).E (fun z => (tuples n k).E (fun w => W (Fin.cons (z i) (z ∘ w)))) - R)
        (fun i => first_replace p i h)
      rwa [Dist.sub,Dist.const] at hx
    have hu : |R - (iid p (k+1)).E W| ≤ (k:ℝ)*(k-1)/2 * (b/n) := by
      rw [iid_succ]
      unfold R
      rw [← p.sub]
      exact p.abs_bound fun x => ih (W := f x) (fun _ => h _)
    rw [Nat.cast_succ]
    refine (abs_sub_le _ R _).trans ((add_le_add hc hu).trans_eq ?_)
    ring

end
end Selection

