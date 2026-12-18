module
public import Selection.Influence

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

abbrev Config (Q : Type) (n : ℕ) := Fin n → Q
abbrev iid {Q : Type} [Fintype Q] (p : Dist Q) (n : ℕ) : Dist (Config Q n) :=
  independent p

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}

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

theorem iid_succ (p : Dist Q) (n : ℕ) (f : Config Q (n+1) → ℝ) :
    (iid p (n+1)).E f = p.E fun x => (iid p n).E fun y => f (Fin.cons x y) := by
  unfold iid
  simp only [← batch_finite,batch]

theorem iid_zero (p : Dist Q) (f : Config Q 0 → ℝ) :
    (iid p 0).E f = f Fin.elim0 := by
  unfold iid
  rw [← batch_finite,batch]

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

def InfluenceBound (R : Rate (Config Q n)) (I : ℝ) :=
  ∀ z i x, diffRate R z (Function.update z i x) ≤ I

/-- Adding the variance due to random observations and the variance due to
    random labels. The latter uses the common tilted intensity coupling. -/
theorem Marked.mixture_variance (r : Marked R a b) (p : Dist Q) (hI : InfluenceBound R I)
    {f : (Config Q n → ℝ) → ℝ} (hf : BTest f) (hD : 0 ≤ D)
    (h : Insertion f a b D) (u : Config Q n → ℝ) (hu : 0 ≤ u) :
    (iid p n).E (fun i => raw (tilt R (fun v => v i)) (fun v => f v ^ 2) u) ≤
      ((iid p n).E (fun i => raw (tilt R (fun v => v i)) f u))^2 +
      n * (D*I)^2 + 2 * D^2 * (b * mass R) := by
  let g (i : Config Q n) := raw (tilt R (fun v => v i)) f u
  have hh : ∀ z i x, |g z - g (Function.update z i x)| ≤ D*I :=
    fun z i x => (r.influence hf h hu _ _).trans
      (mul_le_mul_of_nonneg_left (hI z i x) hD)
  refine ((iid p n).mono fun i => r.conditional_variance i hf h u hu).trans ?_
  rw [Dist.add,Dist.const]
  exact add_le_add_left (iid_variance p hh) _

end
end Selection

