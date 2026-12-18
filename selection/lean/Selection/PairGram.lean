module
public import Selection.Replica

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}

def actual (c : Q) (z : Config Q n) : Copies Q n := .inl (Fin.cons c z)
def ideal (c : Q) : Copies Q n := .inr c

omit [Fintype Q] in
theorem side_gram (L : Rate Q) (x : Copies Q n) (c : Q) (z : Config Q n) :
    gram (pull L (Sum.elim fresh id)) x (actual c z) =
    gram (pull L (Sum.elim fresh id)) x (ideal c) := by
  have he : Sum.elim fresh id (actual c z) = Sum.elim fresh id (ideal (n := n) c) := fresh_cons c z
  simp only [gram,pull_apply,Function.comp_apply,he]

omit [Fintype Q] in
theorem echo_ideal (u : Valid U b) (x : Copies Q n) (c : Q) :
    gram (push U echo) x (ideal c) = 0 := by
  change U (fun v => (echo v x - 1) * (1-1)) = 0
  simpa only [sub_self,mul_zero] using u.toRules.zero

def effect (W : Config Q k → ℝ) (q : Dist (Config Q n)) (x : Copies Q n) (c : Q)
    (j : Fin k) (w : Links n k) (z : Config Q n) :=
  (pairMark W q j w x - 1) * discrepancy (held W j c) q w z

variable [NeZero n]

theorem single_gram (W : Config Q k → ℝ) (s : ℝ) (q : Dist (Config Q n))
    (x : Copies Q n) (c : Q) (z : Config Q n) :
    gram (slotRate s (pairMark W q)) x (actual c z) -
    gram (slotRate s (pairMark W q)) x (ideal c) =
      s * ∑ j, (tuples n k).E (fun w => effect W q x c j w z) := by
  rw [gram,gram,slot_apply,slot_apply,← mul_sub,← sum_sub_distrib]
  refine congrArg (s * ·) (sum_congr rfl fun j _ => ?_)
  rw [← Dist.sub]
  apply Dist.eq
  intro w
  rw [← mul_sub,sub_sub_sub_cancel_right,effect,← pairMark_diff]
  rfl

theorem single_gram_bound (H : Window W a b) (hs : 0 ≤ s) (q : Dist (Config Q n))
    (x : Copies Q n) (c : Q) :
    q.E (fun z => |gram (slotRate s (pairMark W q)) x (actual c z) -
      gram (slotRate s (pairMark W q)) x (ideal c)|) ≤
    s * (k * √(b^2 * fluct W q)) := by
  have he (j) : q.E (fun z => |(tuples n k).E (fun w => effect W q x c j w z)|) ≤
      √(b^2 * fluct W q) :=
    fluct_estimate W q c j (A := fun w => pairMark W q j w x - 1)
      (fun w => sub_one_abs H.one (pairMark_mem H q j w x))
  simp only [single_gram,abs_mul,abs_of_nonneg hs,q.left]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (q.mono fun z => abs_sum_le_sum_abs _ _).trans ?_
  rw [q.sum univ (fun z j => |(tuples n k).E fun w => effect W q x c j w z|)]
  exact (sum_le_sum fun j _ => he j).trans_eq (by simp)

def gramError (k : ℕ) (b T d r : ℝ) :=
  T * (k * √(b^2 * d)) + b^2 * r

theorem paired_gram_bound (H : Window W a b) (hs : s ∈ Set.Icc (0:ℝ) T)
    (L : Rate Q) (u : Valid U b) (q : Dist (Config Q n)) (x : Copies Q n) (c : Q) :
    q.E (fun z => |gram (paired W s L U q) x (actual c z) -
      gram (paired W s L U q) x (ideal c)|) ≤ gramError k b T (fluct W q) (mass U) := by
  let R := slotRate s (pairMark W q)
  have he (z) :
      |gram (paired W s L U q) x (actual c z) - gram (paired W s L U q) x (ideal c)| ≤
      |gram R x (actual c z) - gram R x (ideal c)| + b^2 * mass U := by
    rw [paired,gram_add,gram_add,gram_add,gram_add,side_gram,echo_ideal u,add_zero,
      add_assoc,add_sub_add_left_eq_sub,add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((echo_valid u).gram_bound _ _))
  refine (q.mono he).trans ?_
  rw [q.add,q.const,gramError]
  exact add_le_add ((single_gram_bound H hs.1 q x c).trans
    (mul_le_mul_of_nonneg_right hs.2 (by positivity))) le_rfl

theorem paired_exp_bound (H : Window W a b) (hs : s ∈ Set.Icc (0:ℝ) T)
    (l : Valid L b) (u : Valid U b) (q : Dist (Config Q n))
    (hm : mass L + s*k + mass U ≤ B) (x : Copies Q n) (c : Q) :
    q.E (fun z => |exp (gram (paired W s L U q) x (actual c z)) -
      exp (gram (paired W s L U q) x (ideal c))|) ≤
    replicaCap b B * gramError k b T (fluct W q) (mass U) := by
  have h := (H.pair_valid hs.1 l u q).replica_bound ((paired_mass _ _ _ _ _).trans_le hm)
  refine (q.mono fun z => exp_lip (h x (actual c z)) (h x (ideal c))).trans ?_
  rw [q.left]
  exact mul_le_mul_of_nonneg_left (paired_gram_bound H hs _ u q x c) (replicaCap_pos _ _).le

end
end Selection

