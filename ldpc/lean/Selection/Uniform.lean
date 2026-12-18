module
public import Selection.Clock

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

def smoothed (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ)
    (t : ℝ) (L K : Rate Q) (N : ℕ) (h : ℝ) :=
  smooth (iid p n) (full n W t L) K N h

def penalty (k : ℕ) (ε : ℝ) := (6*k+2)*ε

theorem penalty_pos (k : ℕ) (he : 0 < ε) : 0 < penalty k ε := by
  unfold penalty
  positivity

variable [NeZero n]

theorem Mesh.energy_time [NeZero N] (g : Mesh V a b ε) (H : Window W a b)
    (p : Dist Q) (hh : 0 < h) (r : Valid R b) (hn : n ≤ N)
    (hd : grid N (fun j => netDev V (update (iid p n) (pinned R (netRate V) N h j))) ≤ δ) :
    let ρ := smooth (iid p n) R (netRate V) N h
    energy W (pooled p ρ) ≤ av ρ (gain (graphUnit W)) +
      timeError Q k a b (depError Q h n) + (k:ℝ) * (δ + 2*ε) := by
  let l := (g.marked H.pos.le H.one).toValid
  let u := fun j => update (iid p n) (pinned R (netRate V) N h j)
  let ρ := smooth (iid p n) R (netRate V) N h
  have hh' := pooled_energy p (iid p n) N r l H hh.le
  have hd' := grid_le (N := N) (fun j _ => g.pooled_compare H p (u j))
  rw [grid_add,grid_left,grid_add,grid_const] at hd'
  have ht := (smooth_dep r l H.high hh hn (iid p n)).time H
  have hc : Continuous (fun q : Dist (Config Q n) => energy W (empirical q)) :=
    energy_ct continuous_const empirical_ct
  rw [show av ρ (fun q => energy W (empirical q)) = grid N
    (fun j => av (u j) fun q => energy W (empirical q)) from av_gridLaw _ _ _ hc] at ht
  exact (hh'.trans hd').trans (add_le_add ht
    (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (by positivity)))

def NoContact (p : Dist Q) (n : ℕ) [NeZero n] (W : (Fin k → Q) → ℝ)
    (V : J → Q → ℝ) (T M a b h ε : ℝ) (N : ℕ) :=
  ∀ (t : ℝ) (L : Rate Q), Marked L a b → mass L ≤ M → t ∈ Set.Icc 0 T →
    ∀ μ : Trial Q, let ρ := smoothed p n W t L (netRate V) N h
    (∀ i, probe μ (V i) ≤ probe (pooled p ρ) (V i) + ε) →
      energy W μ < av ρ (gain (graphUnit W)) + penalty k ε

omit [NeZero n] in
theorem Mesh.no_contact (g : Mesh V a b ε) (H : Window W a b) (p : Dist Q)
    (T M : ℝ) (hh : 0 < h) (he : 0 < ε) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      NoContact p n W V T M a b h ε (m*n) := by
  obtain ⟨m,hm,hu⟩ := g.uniform_deviation H p T M hh he
  let : NeZero m := ⟨hm⟩
  refine ⟨m,hm,?_⟩
  filter_upwards [hu,(small_timeError Q k a b h).eventually (gt_mem_nhds he)] with n hdev hn
  intro _ t L l hl ht μ
  dsimp only
  intro hg
  have hi := g.energy_le H hg
  have hy := g.energy_time H p hh (full_valid l.toValid H.bound ht.1)
    (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm)) (hdev t L l hl ht)
  change energy W (pooled p (smoothed p n W t L (netRate V) (m*n) h)) ≤
    av (smoothed p n W t L (netRate V) (m*n) h) (gain (graphUnit W)) + _ + _ at hy
  change timeError Q k a b (depError Q h n) < ε at hn
  unfold penalty
  linarith

end
end Selection

