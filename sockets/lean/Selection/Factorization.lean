module
public import Selection.Independence

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}

def sampled (q : Dist (Config Q n)) (w : Fin d → Fin n) : Dist (Config Q d) :=
  q.image fun z => z ∘ w

def productAt (q : Dist (Config Q n)) (w : Fin d → Fin n) := joint (marg q ∘ w)

def hit (w : Fin d → Fin n) (y : Config Q d) (z : Config Q n) := atom y (z ∘ w)

theorem atom_apply (x y : Q) : atom x y = @ite ℝ (x = y) (Classical.propDecidable _) 1 0 :=
  rfl

theorem sample_hit (q : Dist (Config Q n)) (w : Fin d → Fin n) (y : Config Q d) :
    sampled q w y = q.E (hit w y) := by
  classical
  exact q.eq (fun z => by simp [hit,atom_apply,eq_comm])

theorem marg_indicator (q : Dist (Config Q n)) (i : Fin n) (c : Q) :
    q.E (indicator i c) = marg q i c := by
  classical
  exact q.eq (fun z => by simp [indicator,atom_apply,eq_comm])

theorem hit_cons (w : Fin d → Fin n) (y : Config Q d) (i : Fin n) (c : Q) (z : Config Q n) :
    hit (Fin.cons i w) (Fin.cons c y) z = hit w y z * indicator i c z := by
  classical
  have he : Fin.cons c y = z ∘ (Fin.cons i w : Fin (d+1) → Fin n) ↔
      y = z ∘ w ∧ c = z i := by
    constructor
    · intro h
      exact ⟨funext (fun j => by simpa using congrFun h j.succ),by simpa using congrFun h 0⟩
    rintro ⟨rfl,rfl⟩
    funext j
    cases j using Fin.cases <;> simp
  simp only [hit,indicator,atom_apply,he]
  split_ifs <;> simp_all

theorem productAt_cons (q : Dist (Config Q n)) (w : Fin d → Fin n)
    (y : Config Q d) (i : Fin n) (c : Q) :
    productAt q (Fin.cons i w) (Fin.cons c y) = marg q i c * productAt q w y := by
  simp only [productAt,joint_apply,Fin.prod_univ_succ,Function.comp_apply,Fin.cons_zero,Fin.cons_succ]

def cellErr (w : Fin d → Fin n) (y : Config Q d) (q : Dist (Config Q n)) :=
  |sampled q w y - productAt q w y|

theorem cell_ct (w : Fin d → Fin n) (y : Config Q d) : Continuous (cellErr w y) := by
  refine ((E_p_ct (hit w y)).sub ((Dist.continuous_apply y).comp
    (joint_ct.comp (continuous_pi fun j => marg_ct (Q := Q) (w j))))).abs.congr ?_
  intro q
  exact congrArg (fun x => |x - productAt q w y|) (sample_hit q w y).symm

theorem cell_cons (q : Dist (Config Q n)) (w : Fin d → Fin n)
    (y : Config Q d) (i : Fin n) (c : Q) :
    cellErr (Fin.cons i w) (Fin.cons c y) q ≤
      |covariance q (hit w y) (indicator i c)| + cellErr w y q := by
  rw [cellErr,productAt_cons,sample_hit,funext (hit_cons w y i c)]
  have he : q.E (fun z => hit w y z * indicator i c z) - marg q i c * productAt q w y =
      covariance q (hit w y) (indicator i c) + marg q i c * (sampled q w y - productAt q w y) := by
    rw [covariance,marg_indicator,sample_hit]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg ((marg q i).nn _)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((marg q i).le _)

variable [NeZero n]

theorem WeakDep.cell (h : WeakDep ρ δ) (y : Config Q d) :
    (tuples n d).E (fun w => av ρ (cellErr w y)) ≤ d * δ := by
  induction d with
  | zero =>
    have hz (w : Fin 0 → Fin n) : cellErr w y = fun _ => 0 := by
      funext q
      simp [cellErr,productAt]
    simp [hz]
  | succ d ih =>
    let c := y 0
    let x := Fin.tail y
    have hi (w : Fin d → Fin n) (i : Fin n) :
        av ρ (cellErr (Fin.cons i w) y) ≤ av ρ (fun q =>
          |covariance q (hit w x) (indicator i c)|) + av ρ (cellErr w x) := by
      have he : y = Fin.cons c x := (Fin.cons_self_tail y).symm
      have hc : Continuous fun q => |covariance q (hit w x) (indicator i c)| := (cov_ct _ _).abs
      rw [he,← av_add _ hc (cell_ct _ _)]
      exact av_mono _ (cell_ct _ _) (hc.add (cell_ct _ _)) fun q => cell_cons q w x i c
    have hw (w : Fin d → Fin n) : (uni n).E (fun i => av ρ (cellErr (Fin.cons i w) y)) ≤
        δ + av ρ (cellErr w x) := by
      refine ((uni n).mono (hi w)).trans ?_
      rw [Dist.add,Dist.const]
      exact add_le_add (h (hit w x) (fun z => by
        rw [hit,abs_of_nonneg ((atom x).nn _)]
        exact (atom x).le _) c) le_rfl
    rw [tuples_succ,Dist.swap]
    refine ((tuples n d).mono hw).trans ?_
    rw [Dist.add,Dist.const,Nat.cast_succ]
    linarith [ih x]

end
end Selection

