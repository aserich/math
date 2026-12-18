module
public import Selection.Adjoin

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

omit [Fintype Q] in
theorem sites_succ (n : ℕ) (L : Rate Q) :
    sites (n+1) L = pull (sites n L) old + pull L fresh := by
  ext f
  rw [sites_apply,Fin.sum_univ_succ,Pi.add_apply,pull_apply,sites_apply,add_comm]
  rfl

theorem Valid.sites_cost (l : Valid L b) (p : Dist Q) (n : ℕ) :
    cost (iid p n) (sites n L) = (n:ℝ) * cost p L := by
  induction n with
  | zero =>
    have he : sites 0 L = 0 := by simp [sites]
    simp [he]
  | succ n ih =>
    rw [← adjoin_iid,sites_succ,(l.sites_valid n).adjoin_cost p _ (l.pull fresh)]
    simp only [l.pull_cost,adjoin_fresh,av_const,ih,Nat.cast_succ,add_mul,one_mul]

theorem sites_le_free [NeZero n] (l : Valid L b) (H : Window W a b) (ht : 0 ≤ t)
    (p : Dist Q) : n * cost p L ≤ free p n W t L := by
  rw [free,full,add_comm,← l.sites_cost p n]
  exact (l.sites_valid n).cost_mono (graph_valid H.one H.bound ht) _

def avgCost {S : Type} [Fintype S] (p : Dist S) (N : ℕ) (U : ℕ → Rate S) :=
  grid N (fun i => cost p (U i))

def avgFree (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ)
    (t : ℝ) (L K : Rate Q) (N : ℕ) (h : ℝ) :=
  avgCost (iid p n) N (pinned (full n W t L) K N h) / (n:ℝ)

theorem avgFree_eq (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ)
    (t : ℝ) (L K : Rate Q) (N : ℕ) (h : ℝ) :
    avgFree p n W t L K N h =
      grid N (fun i => free p n W t (L + exposure K N h i)) / (n:ℝ) := by
  simp only [avgFree,avgCost,pinned_full,free]


theorem cost_le_avg (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (H : Window W a b) (l : Valid L b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    cost p L ≤ avgFree p n W t L K N h := by
  rw [avgFree_eq,le_div_iff₀ (cast_pos n),mul_comm]
  refine (grid_const N _).symm.trans_le (grid_le fun i _ => ?_)
  have d := exposure_valid r H.high hh N i
  exact (mul_le_mul_of_nonneg_left (l.cost_mono d p) (cast_pos n).le).trans
    (sites_le_free (l.plus d) H ht p)

theorem density_le_avg (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (H : Window W a b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    density p W t n ≤ avgFree p n W t 0 K N h := by
  rw [density_eq,avgFree,avgCost]
  apply div_le_div_of_nonneg_right _ (cast_pos n).le
  refine (grid_const N _).symm.trans_le (grid_le fun i _ => ?_)
  exact (full_valid (Valid.zero H.one) H.bound ht).cost_mono
    ((exposure_valid r H.high hh N i).sites_valid _) _

theorem avg_le_density (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (H : Window W a b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hc : 0 ≤ C) (hC : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    avgFree p n W t 0 K N h ≤ density p W t n + C * (h * (Fintype.card Q + mass K)) := by
  rw [density_eq,avgFree,avgCost,div_le_iff₀ (cast_pos n),add_mul,div_mul_cancel₀ _ (cast_pos n).ne']
  refine grid_bound fun i hi => ?_
  have l := full_valid (n := n) (Valid.zero H.one) H.bound ht
  have he := l.cost_add_le ((exposure_valid r H.high hh N i).sites_valid n) (iid p n) hC
  rw [sites_mass,mul_left_comm C,mul_comm (n:ℝ)] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exposure_mass r hh i hi.le) hc) (cast_pos n).le))

end
end Selection

