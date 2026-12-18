module
public import Selection.Star

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {f : Config Q n → ℝ} {w : Links n d} {y : Config Q d}

def cellWeight (f : Config Q n → ℝ) (w : Links n d) (y : Config Q d)
    (q : Dist (Config Q n)) :=
  |q.E (fun z => f z * hit w y z) - q.E f * productAt q w y|

theorem productAt_ct (w : Links n d) : Continuous (fun q : Dist (Config Q n) => productAt q w) :=
  joint_ct.comp (continuous_pi fun j => marg_ct (Q := Q) (w j))

theorem cellWeight_ct (f : Config Q n → ℝ) (w : Links n d) (y : Config Q d) :
    Continuous (cellWeight f w y) :=
  ((E_p_ct _).sub ((E_p_ct _).mul ((Dist.continuous_apply y).comp (productAt_ct w)))).abs

theorem cellWeight_cons (f : Config Q n → ℝ) (q : Dist (Config Q n)) (w : Links n d)
    (y : Config Q d) (i : Fin n) (c : Q) :
    cellWeight f (Fin.cons i w) (Fin.cons c y) q ≤
      |covariance q (fun z => f z * hit w y z) (indicator i c)| + cellWeight f w y q := by
  let g := fun z => f z * hit w y z
  have he : (fun z => f z * hit (Fin.cons i w) (Fin.cons c y) z) =
      fun z => g z * indicator i c z := funext fun _ => by rw [hit_cons,← mul_assoc]
  have hh : q.E (fun z => g z * indicator i c z) - q.E f * (marg q i c * productAt q w y) =
      covariance q g (indicator i c) + marg q i c * (q.E g - q.E f * productAt q w y) := by
    rw [covariance,marg_indicator]
    ring
  rw [cellWeight,productAt_cons,he,hh]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg ((marg q i).nn _)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((marg q i).le _)

theorem hit_small (w : Links n d) (y : Config Q d) (z : Config Q n) :
    |hit w y z| ≤ 1 := by rw [hit,abs_of_nonneg ((atom y).nn _)]; exact (atom y).le _

variable [NeZero n]

theorem WeakDep.mixed (h : WeakDep ρ δ) (hf : ∀ z, |f z| ≤ 1) (y : Config Q d) :
    (tuples n d).E (fun w => av ρ (cellWeight f w y)) ≤ d * δ := by
  induction d with
  | zero =>
    have h0 (w : Links n 0) : cellWeight f w y = fun _ => 0 := by
      funext q
      simp [cellWeight,hit,productAt]
    simp [h0]
  | succ d ih =>
    let c := y 0
    let x := Fin.tail y
    let g (w : Links n d) (z : Config Q n) := f z * hit w x z
    have hg (w) (z) : |g w z| ≤ 1 := by
      unfold g
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hit_small _ _ _)).trans (hf z)
    have hi (w : Links n d) (i : Fin n) :
        av ρ (cellWeight f (Fin.cons i w) y) ≤ av ρ (fun q =>
          |covariance q (g w) (indicator i c)|) + av ρ (cellWeight f w x) := by
      have he : y = Fin.cons c x := (Fin.cons_self_tail y).symm
      have hc : Continuous fun q => |covariance q (g w) (indicator i c)| := (cov_ct _ _).abs
      rw [he,← av_add _ hc (cellWeight_ct _ _ _)]
      exact av_mono _ (cellWeight_ct _ _ _) (hc.add (cellWeight_ct _ _ _)) fun q =>
        cellWeight_cons f q w x i c
    have hw (w : Links n d) : (uni n).E (fun i => av ρ (cellWeight f (Fin.cons i w) y)) ≤
        δ + av ρ (cellWeight f w x) := by
      refine ((uni n).mono (hi w)).trans ?_
      rw [Dist.add,Dist.const]
      exact add_le_add (h (g w) (hg w) c) le_rfl
    rw [tuples_succ,Dist.swap]
    refine ((tuples n d).mono hw).trans ?_
    rw [Dist.add,Dist.const,Nat.cast_succ]
    linarith [ih x]

theorem WeakDep.mixed_sum (h : WeakDep ρ δ) (hf : ∀ z, |f z| ≤ 1) (d : ℕ) :
    (tuples n d).E (fun w => av ρ fun q => ∑ y, cellWeight f w y q) ≤ factorError Q d δ := by
  have he (w : Links n d) :
      av ρ (fun q => ∑ y, cellWeight f w y q) = ∑ y, av ρ (cellWeight f w y) :=
    av_sum univ (f := fun q y => cellWeight f w y q) (fun _ _ => cellWeight_ct _ _ _)
  simp only [he]
  rw [(tuples n d).sum univ (fun w y => av ρ (cellWeight f w y))]
  refine (sum_le_sum fun y _ => h.mixed hf y).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,factorError,le_refl]

end
end Selection

