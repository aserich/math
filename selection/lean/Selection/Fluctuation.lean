module
public import Selection.PairError

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {f : Config Q n → ℝ} {w : Links n d} {y : Config Q d}

theorem Dist.mul_E {X Y : Type} [Fintype X] [Fintype Y] (p : Dist X) (q : Dist Y)
    (f : X → ℝ) (g : Y → ℝ) :
    p.E f * q.E g = p.E fun i => q.E fun j => f i * g j := by
  simp only [q.left,p.right]

theorem Dist.second {X Y : Type} [Fintype X] [Fintype Y] (p : Dist X) (q : Dist Y)
    (f : X → Y → ℝ) :
    q.E (fun z => (p.E fun i => f i z)^2) =
      p.E fun i => p.E fun j => q.E fun z => f i z * f j z := by
  simp only [pow_two,p.mul_E p]
  rw [q.swap p]
  exact p.eq fun i => q.swap p _

theorem Dist.E_abs_le_sqrt {X : Type} [Fintype X] (q : Dist X)
    {f : X → ℝ} (h : q.E (fun z => f z^2) ≤ C) :
    q.E (fun z => |f z|) ≤ √C := by
  apply Real.le_sqrt_of_sq_le
  exact (q.jensen_sq _).trans (by simp only [sq_abs]; exact h)

variable [NeZero n]

def fluct (W : Config Q k → ℝ) (q : Dist (Config Q n)) :=
  ∑ c, ∑ j : Fin k, Selection.pairError (held W j c) q

theorem fluct_nn (W : Config Q k → ℝ) (q : Dist (Config Q n)) :
    0 ≤ fluct W q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pairError_nn _ _

theorem fluct_ct (W : Config Q k → ℝ) : Continuous (fluct (n := n) W) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => pairError_ct _

theorem pair_le_fluct (W : Config Q k → ℝ) (q : Dist (Config Q n)) (c : Q) (j : Fin k) :
    Selection.pairError (held W j c) q ≤ fluct W q :=
  (single_le_sum (f := fun i => Selection.pairError (held W i c) q)
    (fun _ _ => pairError_nn _ _) (mem_univ j)).trans
  (single_le_sum (f := fun x => ∑ i, Selection.pairError (held W i x) q)
    (fun _ _ => sum_nonneg fun _ _ => pairError_nn _ _) (mem_univ c))

def fluctBound (Q : Type) [Fintype Q] (k : ℕ) (b δ : ℝ) :=
  (Fintype.card Q:ℝ) * (k * (b^2 * (factorError Q k δ + factorError Q k δ)))

theorem WeakDep.fluctuation (h : WeakDep ρ δ) (H : Window W a b) :
    av ρ (fluct W) ≤ fluctBound Q k b δ := by
  have he (c : Q) :
      av ρ (fun q => ∑ j, Selection.pairError (held W j c) q) =
      ∑ j, av ρ (Selection.pairError (held W j c)) :=
    (av_reg ρ).sum univ (f := fun j => Selection.pairError (held W j c)) fun _ _ => pairError_ct _
  have hx : av ρ (fluct W) = ∑ c, av ρ (fun q => ∑ j, Selection.pairError (held W j c) q) :=
    (av_reg ρ).sum univ (f := fun c q => ∑ j, Selection.pairError (held W j c) q)
      fun _ _ => continuous_finsetSum _ fun _ _ => pairError_ct _
  rw [hx]
  simp only [he]
  refine (sum_le_sum fun c _ => sum_le_sum fun j _ =>
    h.pairError (W := held W j c) H.bpos (fun _ => H.abs _)).trans ?_
  simp [fluctBound]

omit [NeZero n] in
theorem fluct_small (Q : Type) [Fintype Q] (k : ℕ) (b h : ℝ) :
    Tendsto (fun n => fluctBound Q k b (depError Q h n)) atTop (𝓝 0) := by
  have he := small_factor Q k h
  simpa only [add_zero,mul_zero] using!
    ((((he.add he).const_mul (b^2)).const_mul (k:ℝ)).const_mul (Fintype.card Q:ℝ))

theorem fluct_estimate (W : Config Q k → ℝ) (q : Dist (Config Q n)) (c : Q) (j : Fin k)
    {A : Links n k → ℝ} (ha : ∀ w, |A w| ≤ b) :
    q.E (fun z => |(tuples n k).E (fun w => A w * discrepancy (held W j c) q w z)|) ≤
      √(b^2 * fluct W q) := by
  let F := held W j c
  let f := fun w z => A w * discrepancy F q w z
  have hpair (u w) : q.E (fun z => f u z * f w z) ≤ b^2 * covPair F u w q := by
    have he (z) : f u z * f w z =
        A u * A w * (discrepancy F q u z * discrepancy F q w z) := by unfold f;ring
    rw [funext he,q.left]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (ha u) (ha w) (abs_nonneg _) ((abs_nonneg _).trans (ha u))) (abs_nonneg _)
  apply q.E_abs_le_sqrt
  rw [Dist.second (tuples n k) q f]
  refine (Dist.mono _ fun u => Dist.mono _ fun w => hpair u w).trans ?_
  simp only [Dist.left]
  exact mul_le_mul_of_nonneg_left (pair_le_fluct W q c j) (sq_nonneg _)

end
end Selection

