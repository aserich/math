module
public import Selection.Sites

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} {n k : ℕ} {a b C D I M t : ℝ} {W : (Fin k → Q) → ℝ}
  {L K : Rate Q} {R : Rate (Config Q n)}

theorem uni_coord [NeZero n] (j : Fin k) (f : Fin n → ℝ) :
    (Dist.uniform (Fin k → Fin n)).E (fun w => f (w j)) = (Dist.uniform (Fin n)).E f := by
  let p := Dist.uniform (Fin n)
  have hc : Continuous fun w : Fin k → Fin n => f (w j) :=
    continuous_of_discreteTopology
  rw [← batch_uniform,← p.E_mean.resample hc j]
  simp only [Function.update_self]
  exact (p.E_mean.iid k).const _

theorem uni_hits [NeZero n] (i : Fin n) (k : ℕ) (b : ℝ) :
    (Dist.uniform (Fin k → Fin n)).E (fun w => ∑ j, if w j = i then b else 0) =
      k * (b / n) := by
  have he (j : Fin k) :
      (Dist.uniform (Fin k → Fin n)).E (fun w => if w j = i then b else 0) =
      b / n := by
    rw [uni_coord j (fun x => if x = i then b else 0),Dist.uniform_E]
    simp
  rw [Dist.sum (Dist.uniform (Fin k → Fin n)) univ (fun w j => if w j = i then b else 0)]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sites_influence (l : Valid L b) (n : ℕ) :
    InfluenceBound (sites n L) (b * mass L) := by
  intro z i x
  rw [diffRate,sites_apply,sum_eq_single i]
  · simp only [liftSite,Function.update_self]
    exact l.diff_bound _ _
  · intro j _ hj
    simp only [liftSite,Function.update_of_ne hj,sub_self,abs_zero,l.toRules.zero]
  simp

theorem tuple_change (h : ∀ z, W z ∈ Set.Icc 0 b) (z : Config Q n) (i : Fin n)
    (x : Q) (w : Fin k → Fin n) :
    |tupleTest W w z - tupleTest W w (Function.update z i x)| ≤
      ∑ j, if w j = i then b else 0 := by
  have h1 := h (z ∘ w)
  have h2 := h ((Function.update z i x) ∘ w)
  have hb : 0 ≤ b := h1.1.trans h1.2
  by_cases he : ∃ j, w j = i
  · obtain ⟨j,hj⟩ := he
    have hh := single_le_sum (f := fun l => if w l = i then b else 0)
      (fun l _ => by split <;> first | exact hb | exact le_rfl) (mem_univ j)
    rw [ite_eq_left hj] at hh
    unfold tupleTest
    exact (abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩).trans hh
  have hne := not_exists.mp he
  have hg : Function.update z i x ∘ w = z ∘ w :=
    funext fun j => Function.update_of_ne (hne j) _ _
  simp [tupleTest,hg,hne]

theorem graph_influence [NeZero n] (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) :
    InfluenceBound (graphRate (V := Fin n) W t) (b * (k*t)) := by
  intro z i x
  rw [diffRate,graph_eq,Fintype.card_fin,Pi.smul_apply,smul_eq_mul,graphUnit,draw]
  refine (mul_le_mul_of_nonneg_left ((Dist.uniform _).mono (tuple_change h z i x))
    (by positivity)).trans_eq ?_
  rw [uni_hits]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem full_influence [NeZero n] (r : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) : InfluenceBound (full n W t L) (b * (k*t + mass L)) := by
  intro z i x
  rw [mul_add]
  exact add_le_add (graph_influence h ht z i x) (sites_influence r _ z i x)

def evidenceCoeff (k : ℕ) (a b T M : ℝ) := errCoeff a b (b * (k*T + M)) (T + M)

theorem full_err [Fintype Q] [NeZero n] (r : Marked L a b) (ha : 0 < a)
    (h : ∀ z, W z ∈ Set.Icc a b) {T : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hl : mass L ≤ M) (p : Dist Q) :
    err (iid p n) (full n W t L) ≤ evidenceCoeff k a b T M * Real.sqrt n := by
  have hw : ∀ z, W z ∈ Set.Icc 0 b := fun z => ⟨ha.le.trans (h z).1,(h z).2⟩
  apply (full_marked r h ht.1).log_evidence ha p (I := b * (k*T+M)) (M := T+M)
  · intro z i x
    exact (full_influence r.toValid hw ht.1 z i x).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hl) r.nn)
  rw [full_mass]
  exact mul_le_mul_of_nonneg_left (add_le_add ht.2 hl) (by positivity)

end
end Selection

