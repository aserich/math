module
public import Selection.TimeGain

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}

variable {u : ℕ → Trial Q} {μ ν ξ : Trial Q}

def Ascending (u : ℕ → Trial Q) : Prop := ∀ i j, i ≤ j → Below (u i) (u j)

theorem gridLaw_one (p : Dist Q) (u : ℕ → Trial Q) : gridLaw p 1 u = u 0 := by
  apply av_ext
  intro f hf
  rw [av_gridLaw _ _ _ hf]
  simp [grid]

theorem gridLaw_succ (p : Dist Q) (N : ℕ) [NeZero N] (u : ℕ → Trial Q)
    {f : Dist Q → ℝ} (hf : Continuous f) :
    ((N:ℝ)+1) * av (gridLaw p (N+1) u) f =
      (N:ℝ) * av (gridLaw p N u) f + av (u N) f := by
  rw [av_gridLaw _ _ _ hf,av_gridLaw _ _ _ hf,grid,grid,sum_range_succ,← Nat.cast_succ,
    mul_div_cancel₀ _ (cast_pos (N+1)).ne',mul_div_cancel₀ _ (cast_pos N).ne']

theorem Ascending.prefix (hu : Ascending u) (p : Dist Q) (N : ℕ) [NeZero N] :
    Below (gridLaw p N u) (gridLaw p (N+1) u) ∧ Below (gridLaw p (N+1) u) (u N) := by
  constructor
  · intro f hf
    have hl : av (gridLaw p N u) f ≤ av (u N) f := by
      rw [av_gridLaw _ _ _ hf.ct]
      exact grid_bound fun i hi => hu i N hi.le f hf
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N+1 by positivity)
    rw [gridLaw_succ p N u hf.ct]
    linarith
  intro f hf
  rw [av_gridLaw _ _ _ hf.ct]
  exact grid_bound fun i hi => hu i N (Nat.lt_succ_iff.mp hi) f hf

theorem gridLaw_cross (p : Dist Q) (N : ℕ) [NeZero N] (u : ℕ → Trial Q)
    (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    ((N:ℝ)+1) * cross W μ (gridLaw p (N+1) u) =
      (N:ℝ) * cross W μ (gridLaw p N u) + cross W μ (u N) := by
  simpa only [av_messages_gain,one_mul] using
    gridLaw_succ p N u (messages_reg 1 W μ).gain_ct

theorem Ascending.energy_sum (hu : Ascending u) (p : Dist Q) (N : ℕ)
    (h : ∀ z, W z ∈ Set.Icc 0 b) :
    (N:ℝ) * energy W (gridLaw p N u) ≤ ∑ j ∈ range N, energy W (u j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hz : N = 0
    · simp [hz,gridLaw_one]
    let : NeZero N := ⟨hz⟩
    obtain ⟨hl,hr⟩ := hu.prefix p N
    have he := gridLaw_cross p N u W (gridLaw p (N+1) u)
    rw [cross_self] at he
    have h1 := mul_le_mul_of_nonneg_left (cross_tangent h (Or.inr hl))
      (show 0 ≤ (N:ℝ) by positivity)
    have h2 := cross_tangent h (Or.inl hr)
    rw [sum_range_succ,Nat.cast_succ]
    linarith

theorem Ascending.jensen (hu : Ascending u) (p : Dist Q) (N : ℕ) [NeZero N]
    (h : ∀ z, W z ∈ Set.Icc 0 b) :
    energy W (gridLaw p N u) ≤ grid N (fun j => energy W (u j)) := by
  rw [grid,le_div_iff₀ (cast_pos N),mul_comm]
  exact hu.energy_sum p N h

theorem pinned_add (R : Rate (Config Q n)) (K : Rate Q) (N : ℕ) (h : ℝ) (i j : ℕ) :
    pinned R K N h (i+j) = pinned R K N h i + sites n (exposure K N h j) := by
  rw [pinned,pinned,exposure,dose_add,add_smul,sites_add,add_assoc]
  rfl

theorem pinned_ascending (r : Valid R b) (l : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h)
    (N : ℕ) (q : Dist (Config Q n)) :
    Ascending (fun i => update q (pinned R K N h i)) := by
  intro i j hij
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [pinned_add]
  exact (pinned_valid r l hb hh N i).below_add ((exposure_valid l hb hh N d).sites_valid n) q

variable [NeZero n]

theorem pooled_grid (p : Dist Q) (q : Dist (Config Q n)) (N : ℕ) [NeZero N]
    (u : ℕ → Trial (Config Q n)) :
    pooled p (gridLaw q N u) = gridLaw p N (fun j => pooled p (u j)) := by
  apply av_ext
  intro f hf
  rw [av_pooled _ _ hf,av_gridLaw q N u (f := fun z => av (empirical z) f)
    ((av_ct hf).comp empirical_ct),av_gridLaw _ _ _ hf]
  simp only [av_pooled _ _ hf]

theorem pooled_energy (p : Dist Q) (q : Dist (Config Q n)) (N : ℕ) [NeZero N]
    (r : Valid R b) (l : Valid K b) (H : Window W a b) (hh : 0 ≤ h) :
    energy W (pooled p (smooth q R K N h)) ≤
      grid N (fun j => energy W (pooled p (update q (pinned R K N h j)))) := by
  rw [smooth,pooled_grid]
  exact Ascending.jensen (fun i j hij => pooled_below p
    (pinned_ascending r l H.high hh N q i j hij)) p N H.bound

end
end Selection

