module
public import Selection.BridgeAverage

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}
variable {ε z r d opt : ℝ} {Ψ : Statistic Q} {N : ℕ}

def addTest (p : Dist Q) (U : Rate (Config Q (n+1))) (Ψ : Statistic Q) (q : Dist (Config Q n)) :=
  av (update (adjoin p q) U) (inspect Ψ 0)
def addCost (p : Dist Q) (U : Rate (Config Q (n+1))) (q : Dist (Config Q n)) :=
  cost (adjoin p q) U

theorem addTest_ct (p : Dist Q) (u : Valid U b) (hΨ : Continuous Ψ) :
    Continuous (addTest p U Ψ) :=
  (av_ct (inspect_ct hΨ 0)).comp (u.update_ct.comp (adjoin_ct p))

theorem addCost_ct (p : Dist Q) (u : Valid U b) : Continuous (addCost p U) :=
  u.cost_ct.comp (adjoin_ct p)

theorem Valid.adjoin_test (r : Valid R b) (p : Dist Q) (q : Dist (Config Q n))
    (u : Valid U a) (hΨ : Continuous Ψ) :
    av (update (adjoin p q) (Selection.pull R old + U)) (inspect Ψ 0) =
      av (update q R) (addTest p U Ψ) := by
  have hc : Continuous fun x => av (update x U) (inspect Ψ 0) :=
    (av_ct (inspect_ct hΨ 0)).comp u.update_ct
  rw [(r.pull old).tower u _ (inspect_ct hΨ 0),r.adjoin_update p q hc]
  rfl

variable [NeZero n]

def addition (n : ℕ) [NeZero n] (W : Config Q k → ℝ) (T : ℝ) (L : Rate Q) :=
  inserted W (earlier k T n) L (restRate n W T)

omit [Fintype Q] in
theorem Window.addition_valid (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (l : Valid L b) (n : ℕ) [NeZero n] :
    Valid (addition n W T L) b :=
  H.insert_valid (earlier_mem _ _ ht).1 l (H.rest_valid hk ht _)

theorem insertion_cost (H : Window W a b) (hk : 1 ≤ k) (p : Dist Q)
    (ht : 0 ≤ T) (l : Valid L b) (n : ℕ) [NeZero n] :
    free p (n+1) W T L = free p n W (earlier k T n) L +
      av (ensemble p n W (earlier k T n) L) (addCost p (addition n W T L)) := by
  have r := full_valid (n := n) l H.bound (earlier_mem k n ht).1
  rw [free,full_insertion,← adjoin_iid]
  exact r.adjoin_cost p _ (H.addition_valid hk ht l n)

theorem insertion_zero (H : Window W a b) (hk : 1 ≤ k) (p : Dist Q)
    (ht : 0 ≤ T) (l : Valid L b) (n : ℕ) [NeZero n] (hΨ : Centered Ψ) :
    av (ensemble p n W (earlier k T n) L) (addTest p (addition n W T L) Ψ) = 0 := by
  have r := full_valid (n := n) l H.bound (earlier_mem k n ht).1
  have hh := hΨ.cancel p H ht l (0 : Fin (n+1))
  rw [ensemble,full_insertion,← adjoin_iid] at hh
  exact (r.adjoin_test p _ (H.addition_valid hk ht l n) hΨ.ct).symm.trans hh

theorem lower_increment (H : Window W a b) (p : Dist Q)
    (ht : 0 ≤ T) (l : Valid L b) (n : ℕ) [NeZero n] :
    correction k T n * av (ensemble p n W (earlier k T n) L) (gain (graphUnit W)) ≤
      free p n W T L - free p n W (earlier k T n) L := by
  have r := full_valid (n := n) l H.bound (earlier_mem k n ht).1
  have u := graph_valid (V := Fin n) H.one H.bound
    (sub_nonneg.mpr (earlier_mem k n ht).2)
  have he := (r.cost_add_bounds u (iid p n)).1
  rw [av_gain_graph,full,add_right_comm,← graph_add,add_sub_cancel] at he
  exact he

theorem increment_le (H : Window W a b) (hk : 1 ≤ k) (p : Dist Q)
    (ht : 0 ≤ T) (l : Valid L b) (n : ℕ) [NeZero n] :
    free p (n+1) W T L - free p n W T L ≤
    av (ensemble p n W (earlier k T n) L) (addCost p (addition n W T L)) -
      correction k T n * av (ensemble p n W (earlier k T n) L) (gain (graphUnit W)) := by
  rw [insertion_cost H hk p ht l n]
  linarith [lower_increment H p ht l n]

theorem correction_ge (hk : 1 ≤ k) (ht : 0 ≤ T) (n : ℕ) :
    ((k:ℝ)-1) * earlier k T n ≤ correction k T n := by
  have he : ((k:ℝ)-1) * earlier k T n = ∑ _ ∈ range (k-1), earlier k T n := by
    simp [Nat.cast_sub hk]
  rw [correction_eq,he,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [earlier,mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (ratio_nonneg _) (ratio_le _)
    (Nat.succ_le_of_lt (mem_range.mp hi))) ht

theorem Window.energy_correction (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (q : Dist (Config Q n)) :
    ((k:ℝ)-1) * earlier k T n * energy W (empirical q) ≤
      correction k T n * energy W (empirical q) :=
  mul_le_mul_of_nonneg_right (correction_ge hk ht n) (energy_nn H.bound _)

end
end Selection

