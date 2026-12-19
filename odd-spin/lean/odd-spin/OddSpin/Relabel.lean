module
public import OddSpin.ShapeLaw

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Pullbacks of arrays -/

variable {n l j : ℕ} {T U A : Shape} {σ : ℕ → ℕ}

def pick (n : ℕ) (σ : ℕ → ℕ) (T : Shape) : Shape :=
  fun i j => if i < n ∧ j < n then T (σ i) (σ j) else 0

@[fun_prop] lemma pick_meas (n : ℕ) (σ : ℕ → ℕ) : Measurable (pick n σ) := by
  apply Measurable.of_eval; intro i
  apply Measurable.of_eval; intro j
  by_cases h : i < n ∧ j < n <;> simp only [pick, h,ite_false] <;> fun_prop

lemma pick_at {i j : ℕ} (hi : i < n) (hj : j < n) :
    pick n σ T i j = T (σ i) (σ j) := ite_eq_left ⟨hi,hj⟩

lemma Valid.pick_valid (hT : Valid l T) (h : ∀ i < n, σ i < l) : Valid n (pick n σ T) := by
  constructor
  · intro i j; unfold pick; split <;> first | exact hT.nn _ _ | exact le_rfl
  · intro i j; unfold pick; split <;> first | exact hT.le _ _ | exact zero_le_one
  · intro i
    by_cases hi : i<n
    · rw [pick_at hi hi,ite_eq_left hi,hT.refl (h i hi)]
    simp [pick,hi]
  · intro i j
    simp only [pick,and_comm, hT.comm (σ i) (σ j)]
  · intro i j k
    by_cases hi : i<n <;> by_cases hj : j<n <;> by_cases hk : k<n <;>
      simp only [pick,hi,hj,hk,and_true,and_false,ite_false,ite_true,min_self]
    all_goals first | exact hT.ultra _ _ _ | exact hT.nn _ _ |
      exact min_le_left _ _ | exact min_le_right _ _ | exact le_rfl

lemma Valid.pick_id (hT : Valid n T) : pick n id T = T := by
  ext i j
  by_cases hi : i<n
  · by_cases hj : j<n
    · exact pick_at hi hj
    simp [pick,hj,hT.comm i j,hT.upper (not_lt.mp hj)]
  simp [pick,hi,hT.upper (not_lt.mp hi)]

lemma pick_comp {γ : ℕ → ℕ} (h : ∀ i < n, σ i < l) (T : Shape) :
    pick n σ (pick l γ T) = pick n (γ ∘ σ) T := by
  funext i j
  by_cases he : i<n ∧ j<n
  · rw [pick_at he.1 he.2,pick_at (h i he.1) (h j he.2),pick_at he.1 he.2]
    rfl
  simp only [pick,he,ite_false]

lemma pick_congr {γ : ℕ → ℕ} (h : ∀ i < n, σ i = γ i) (T : Shape) :
    pick n σ T = pick n γ T := by
  funext i j
  by_cases he : i<n ∧ j<n
  · rw [pick_at he.1 he.2,pick_at he.1 he.2,h _ he.1,h _ he.2]
  simp only [pick,he,ite_false]

def Correct (n l : ℕ) (σ : ℕ → ℕ) :=
  MeasurePreserving (pick n σ) (law l) (law n)

lemma correct_of_above (h : ∀ i < n, σ i < l)
    (he : ∀ A, Boxed n A →
      (∫ U, yes (above n A (pick n σ U)) ∂law l) = ∫ U, yes (above n A U) ∂law n) :
    Correct n l σ := by
  have hi := pick_meas n σ
  have hh : IsProbabilityMeasure ((law l).map (pick n σ)) :=
    ⟨by rw [Measure.map_apply hi MeasurableSet.univ]; simp⟩
  refine ⟨hi,shape_ext ?_ (valid_ae n) ?_⟩
  · refine (ae_map_iff hi.aemeasurable (valid_meas _)).mpr ?_
    filter_upwards [valid_ae l] with T ht using ht.pick_valid h
  intro A hA
  rw [integral_map hi.aemeasurable (above_meas n A).aestronglyMeasurable,he _ hA]

lemma Correct.combine {k : ℕ} {γ : ℕ → ℕ} (h : Correct n l σ)
    (hσ : ∀ i < n, σ i < l) (hg : Correct l k γ) : Correct n k (γ ∘ σ) := by
  have he : pick n (γ ∘ σ) = pick n σ ∘ pick l γ := funext fun T => (pick_comp hσ T).symm
  rw [Correct,he]
  exact MeasurePreserving.comp h hg

lemma Valid.agrees_eq (h : Valid n T) (g : Valid n U) (he : Agrees n T U) :
    T = U := by
  rw [← h.pick_id,← g.pick_id]
  ext i j
  by_cases hv : i<n ∧ j<n
  · rw [pick_at hv.1 hv.2,pick_at hv.1 hv.2]; exact he _ hv.1 _ hv.2
  simp [pick,hv]

lemma correct_id (n : ℕ) : Correct n n id := by
  have hi : pick n id =ᵐ[law n] id := by
    filter_upwards [valid_ae n] with T h using h.pick_id
  exact ⟨pick_meas _ _ ,(Measure.map_congr hi).trans Measure.map_id⟩

lemma above_congr (h : Agrees n T U) : above n A T ↔ above n A U := by
  unfold above
  exact forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h _ hi _ hj]

lemma restrict_succ (n : ℕ) : Correct n (n+1) id := by
  apply correct_of_above (σ:=id) (l:=n+1) (fun i hi => Nat.lt_succ_of_lt hi)
  intro A _
  by_cases hn : n=0
  · simp [hn,above]
  have hh : Measurable (fun U => yes (above n A (pick n id U))) :=
    (above_meas _ _).comp (pick_meas _ _)
  rw [grow_integral (Nat.pos_of_ne_zero hn) hh (fun _ => yes_bd _)]
  have he (T : Shape) :
      fresh n T (fun U => yes (above n A (pick n id U))) = n * yes (above n A T) := by
    rw [← fresh_const]
    apply fresh_congr
    intro j _ t _
    have hag : Agrees n T (pick n id (add T n j t)) :=
      fun _ hi _ hk => by rw [pick_at hi hk]; exact (add_old hi.ne hk.ne).symm
    exact congrArg yes (propext (above_congr hag).symm)
  simp_rw [he]
  rw [integral_const_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]

theorem restrict (h : n ≤ l) : Correct n l id := by
  induction h with
  | refl => exact correct_id _
  | step h ih => exact ih.combine (fun _ hi => hi.trans_le h) (restrict_succ _)

end
end OddSpin.Tree
