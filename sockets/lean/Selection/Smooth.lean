module
public import Selection.Grid

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

def gridLaw {S : Type} [Fintype S] (p : Dist S) (N : ℕ) (m : ℕ → Trial S) : Trial S :=
  mixLaw p (grid N) m

theorem av_gridLaw {S : Type} [Fintype S] (p : Dist S) (N : ℕ) [NeZero N] (m : ℕ → Trial S)
    {f : Dist S → ℝ} (hf : Continuous f) :
    av (gridLaw p N m) f = grid N (fun i => av (m i) f) :=
  av_mixLaw (grid_mean N) p continuous_of_discreteTopology hf

theorem gridLaw_ct {S Z : Type} [Fintype S] [TopologicalSpace Z] (p : Dist S)
    (N : ℕ) [NeZero N] {m : Z → ℕ → Trial S} (h : ∀ i, Continuous fun z => m z i) :
    Continuous fun z => gridLaw p N (m z) := by
  refine law_ct fun f hf => ?_
  simp only [av_gridLaw _ _ _ hf,grid]
  exact (continuous_finsetSum _ fun i _ => (av_ct hf).comp (h i)).div_const _

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}

variable {K : Rate Q} {N : ℕ} {h : ℝ}

def exposure (K : Rate Q) (N : ℕ) (h : ℝ) (j : ℕ) := dose N h j • (pins Q + K)
def pinned (R : Rate (Config Q n)) (K : Rate Q) (N : ℕ) (h : ℝ) (j : ℕ) :=
  R + sites n (exposure K N h j)

def smooth (q : Dist (Config Q n)) (R : Rate (Config Q n)) (K : Rate Q) (N : ℕ) (h : ℝ) :=
  gridLaw q N fun j => update q (pinned R K N h j)

theorem pinned_step (R : Rate (Config Q n)) (K : Rate Q) (N : ℕ) (h : ℝ) (j : ℕ) :
    pinned R K N h (j+1) =
      pinned R K N h j + sites n (stepSize N h • (pins Q + K)) := by
  rw [pinned,pinned,exposure,dose_step,add_smul,sites_add,add_assoc]
  rfl

theorem pinned_full (W : (Fin k → Q) → ℝ) (L K : Rate Q) (t : ℝ) (n N : ℕ)
    (h : ℝ) (j : ℕ) : pinned (full n W t L) K N h j =
    full n W t (L + exposure K N h j) := by rw [pinned,full_plus]

theorem exposure_valid (l : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h) (N j : ℕ) :
    Valid (exposure K N h j) b :=
  (((pins_marked Q ⟨le_rfl,zero_le_one⟩ hb).toValid.plus l).scale (dose_nn N hh j))

theorem pinned_valid (r : Valid R b) (l : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h)
    (N j : ℕ) : Valid (pinned R K N h j) b :=
  r.plus ((exposure_valid l hb hh N j).sites_valid n)

theorem smoothed_bary (r : Valid R b) (l : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h)
    (N : ℕ) [NeZero N] (q : Dist (Config Q n)) : Bary q (smooth q R K N h) :=
  mix_bary (grid_mean N) continuous_of_discreteTopology fun j =>
    (pinned_valid r l hb hh N j).update_bary q

def pinBound (Q : Type) [Fintype Q] (h : ℝ) := 1 / (h * pinFactor Q h)

theorem pinBound_pos (Q : Type) [Fintype Q] (hh : 0 < h) : 0 < pinBound Q h :=
  div_pos zero_lt_one (mul_pos hh (pinFactor_pos _ _))

/-- Uniform in grid size once N dominates the number of vertices. -/
theorem pin_budget [NeZero N] (r : Valid R b) (l : Valid K b) (hb : 2 ≤ b)
    (hh : 0 < h) (hn : n ≤ N) (q : Dist (Config Q n))
    {f : Config Q n → ℝ} (hf : ∀ z, |f z| ≤ 1) (c : Q) :
    av (smooth q R K N h) (varList f c) ≤ pinBound Q h := by
  let m := fun j => update q (pinned R K N h j)
  let F := fun j => av (m j) (moment f)
  have he (j : ℕ) : F j ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨(av_mean (m j)).pos (moment_ct f) (fun _ _ => sq_nonneg _),?_⟩
    exact (av_mono (m j) (moment_ct f) continuous_const (fun x => by
      unfold moment
      nlinarith [abs_le.mp (x.abs_bound hf)])).trans_eq (av_const _ 1)
  have hl (j : ℕ) : stepSize N h * pinFactor Q h * av (m j) (varList f c) ≤ F (j+1)-F j := by
    unfold F m
    rw [pinned_step]
    exact clock_gain (pinned_valid r l hb hh.le N j) l q (step_nn N hh.le)
      (step_mul_le hh.le hn) f c
  have hx := grid_le (N := N) (fun j _ => hl j)
  rw [grid_left,grid_tel] at hx
  rw [smooth,av_gridLaw q N _ (varList_ct f c),pinBound,
    le_div_iff₀ (mul_pos hh (pinFactor_pos _ _))]
  have hn' := cast_pos N
  rw [stepSize,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn'] at hx
  change grid N (fun j => av (m j) (varList f c)) * _ ≤ _
  linarith [(he N).2,(he 0).1]

end
end Selection

