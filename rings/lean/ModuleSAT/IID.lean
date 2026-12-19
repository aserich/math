module
public import ModuleSAT.FiniteLaw

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {C : ℝ}

abbrev Config (Q : Type) (n : ℕ) := Fin n → Q
def iid (p : ModuleSAT.Dist Q) (n : ℕ) : ModuleSAT.Dist (Config Q n) :=
  ⟨fun z => ∏ i, p (z i), fun z => prod_nonneg (fun _ _ => p.2.1 _), by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Q) => p x)]
    simp [p.one]⟩

theorem iid_succ (p : ModuleSAT.Dist Q) (n : ℕ) (f : Config Q (n+1) → ℝ) :
    (iid p (n+1)).E f = p.E fun x => (iid p n).E fun y => f (Fin.cons x y) := by
  change (∑ z : Fin (n+1) → Q, (∏ i, p (z i)) * f z) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Q)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  unfold Dist.E
  simp only [Finset.mul_sum,mul_assoc]
  rfl

theorem iid_zero (p : ModuleSAT.Dist Q) (f : Config Q 0 → ℝ) :
    (iid p 0).E f = f Fin.elim0 := by
  have he (v : Config Q 0) : f v = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
  exact (Dist.eq _ he).trans (Dist.const _ _)

theorem Dist.square (p : Dist Q) (f : Q → ℝ) (x : ℝ) :
    p.E (fun i => (f i - x)^2) = p.E (fun i => f i ^ 2) - 2*x*p.E f + x^2 := by
  rw [show (fun i => (f i - x)^2) = fun i => f i^2 - 2*x*f i + x^2 from
    funext fun _ => by ring,p.add,p.sub,p.left,p.const]

theorem Dist.jensen_sq (p : Dist Q) (f : Q → ℝ) : (p.E f)^2 ≤ p.E (fun i => f i^2) := by
  have h := p.nonneg (f := fun i => (f i - p.E f)^2) (fun _ => sq_nonneg _)
  rw [p.square] at h
  linarith

theorem Dist.variance (p : Dist Q) {f : Q → ℝ} (h : ∀ i j, |f i - f j| ≤ C) :
    p.E (fun i => f i^2) ≤ (p.E f)^2 + C^2 := by
  have hh (i : Q) : |f i - p.E f| ≤ C := by
    have hc := p.abs_bound (f := fun j => f i - f j) (h i)
    rwa [p.sub,p.const] at hc
  have h' := p.mono (f := fun i => (f i - p.E f)^2) (g := fun _ => C^2)
    fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh i) _
  rw [p.square,p.const] at h'
  linarith

/-- Bounded differences for an independent finite prior. -/
theorem iid_variance (p : Dist Q) {f : Config Q n → ℝ}
    (h : ∀ z i x, |f z - f (Function.update z i x)| ≤ C) :
    (iid p n).E (fun z => f z ^ 2) ≤ ((iid p n).E f)^2 + n * C^2 := by
  induction n with
  | zero => simp [iid_zero]
  | succ n ih =>
    let g (x : Q) := (iid p n).E fun z => f (Fin.cons x z)
    have hh (x y : Q) : |g x - g y| ≤ C := by
      unfold g
      rw [← Dist.sub]
      apply Dist.abs_bound
      intro z
      simpa only [Fin.update_cons_zero] using h (Fin.cons x z) 0 y
    have hs (x : Q) := ih (f := fun z => f (Fin.cons x z))
      (fun z i y => by simpa only [Fin.cons_update] using h (Fin.cons x z) i.succ y)
    rw [iid_succ,iid_succ]
    refine (p.mono hs).trans ?_
    rw [p.add,p.const,Nat.cast_succ]
    change p.E (fun x => g x ^ 2) + _ ≤ (p.E g)^2 + _
    linarith [p.variance hh]


theorem iid_map {V : Type} [Fintype V] (P : Dist Q) (v : Q → V) (k : ℕ) (g : Config V k → ℝ) :
    (iid P k).E (fun y => g (v ∘ y)) = (iid (P.image v) k).E g := by
  induction k with
  | zero =>
    rw [iid_zero,iid_zero]
    exact congrArg g (Subsingleton.elim _ _)
  | succ k ih =>
    rw [iid_succ,iid_succ,Dist.image_E]
    apply Dist.eq
    intro x
    rw [← ih (fun y => g (Fin.cons (v x) y))]
    apply Dist.eq
    intro y
    apply congrArg g
    funext j
    cases j using Fin.cases <;> simp

theorem iid_refresh (P : Dist Q) (i : Fin k) (f : Config Q k → ℝ) :
    (iid P k).E f =
      (iid P k).E fun x => P.E fun a => f (Function.update x i a) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [iid_succ,iid_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.update_cons_zero,Dist.const]
      exact Dist.swap _ _ _
    | succ i =>
      apply Dist.eq
      intro x
      simp only [← Fin.cons_update]
      exact ih i (fun y => f (Fin.cons x y))

end
end ModuleSAT
