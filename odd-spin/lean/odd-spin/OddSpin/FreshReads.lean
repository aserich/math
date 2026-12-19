module
public import OddSpin.ForwardDerivative

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Finite-valued observables under a fresh extension -/

variable {n i : ℕ} {ms : List ℝ} {T U : Shape} {f : Shape → ℝ} {C : ℝ}

lemma EqualAt.born (he : EqualAt n ms T U) (hi : i < n) {m : ℝ} (hm : m ∈ ms) :
    m ≤ Tree.born T i ↔ m ≤ Tree.born U i := by
  by_cases h : i = 0
  · simp [h,Tree.born]
  have : Nonempty (Fin i) := ⟨⟨0,Nat.pos_of_ne_zero h⟩⟩
  rw [← not_lt,← not_lt (b:=m),Tree.born,Tree.born,Finite.ciSup_lt_iff,Finite.ciSup_lt_iff]
  exact not_congr (forall_congr' fun j => by
    rw [← not_le,← not_le (b:=U i j),he m hm i hi j (j.isLt.trans hi)])

lemma EqualAt.append (he : EqualAt n ms T U) (hi : i < n) (t : ℝ) :
    EqualAt (n+1) ms (add T n i t) (add U n i t) := by
  intro m hm a ha b hb
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb|rfl
  · rw [add_old ha.ne hb.ne,add_old ha.ne hb.ne,he m hm _ ha _ hb]
  · rw [add_rev ha.ne,add_rev ha.ne,le_min_iff,le_min_iff,le_max_iff,le_max_iff,
      he m hm _ hi _ ha,he.born hi hm]
  · rw [add_new hb.ne,add_new hb.ne,le_min_iff,le_min_iff,le_max_iff,le_max_iff,
      he m hm _ hi _ hb,he.born hi hm]
  simp [add]

lemma Reads.fresh (h : Reads (n+1) ms f) : Reads n ms (fun T => Tree.fresh n T f) := by
  intro T U he
  exact Finset.sum_congr rfl (fun i hi => integral_congr_ae (Eventually.of_forall fun t =>
    h _ _ (he.append (Finset.mem_range.mp hi) t)))

lemma Good.append (h : Good n T) (hi : i<n) {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    Good (n+1) (add T n i t) := by
  have hborn := born_lt (T:=T) (i:=i) (t:=1) zero_lt_one
    (fun j hj => h.lt i hi j (hj.trans hi) (Ne.symm hj.ne))
  have hl := max_lt hborn ht.2
  refine ⟨h.toValid.add_valid i ⟨ht.1,ht.2.le⟩,?_⟩
  intro j hj k hk hne
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|rfl
  · rw [add_old hj.ne hk.ne]; exact h.lt j hj k hk hne
  · rw [add_rev hj.ne]; exact (min_le_right _ _).trans_lt hl
  · rw [add_new hk.ne]; exact (min_le_right _ _).trans_lt hl
  · contradiction

lemma Good.more (h : Good n T) (hi : i < n) :
    ∀ᵐ t ∂Replica.unit, Good (n+1) (add T n i t) := by
  unfold Replica.unit
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
    Measure.ae_ne _ 1] with t ht hn
  exact h.append hi ⟨ht.1.le,lt_of_le_of_ne ht.2 hn⟩

lemma Good.bound (h : Good n T) (hf : ∀ U, Good (n+1) U → |f U| ≤ C) :
    |fresh n T f| ≤ n*C := by
  have hi (i : ℕ) (hi : i < n) : |∫ t, f (add T n i t) ∂Replica.unit| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (by
      filter_upwards [h.more hi] with t ht using (Real.norm_eq_abs _).trans_le (hf _ ht))).trans
      (by simp)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i hi' => hi i (Finset.mem_range.mp hi'))).trans ?_)
  simp


end
end OddSpin.Layer
