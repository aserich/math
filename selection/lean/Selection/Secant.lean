module
public import Selection.SiteCost

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

variable [NeZero N] {D' : Rate (Config Q n)}

theorem pin_secant (r : Valid R b) (l : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h)
    (u : Valid D' b) (q : Dist (Config Q n)) (hs : 0 ≤ s) :
    let F (A) := avgCost q N (pinned A K N h)
    let G (A) := av (smooth q A K N h) (gain D')
    s * G R ≤ F (R + s • D') - F R ∧ F (R + s • D') - F R ≤ s * G (R + s • D') := by
  dsimp only [avgCost,smooth]
  rw [av_gridLaw _ _ _ u.gain_ct,av_gridLaw _ _ _ u.gain_ct,
    ← grid_sub,← grid_left,← grid_left]
  have hi (i : ℕ) := (pinned_valid r l hb hh N i).cost_add_bounds (u.scale hs) q
  have he : gain (s • D') = fun x => s * gain D' x := rfl
  have hp (i : ℕ) : pinned (R + s • D') K N h i = pinned R K N h i + s • D' := by
    rw [pinned,pinned,add_right_comm]
  constructor
  · apply grid_le
    intro i _
    have hl := (hi i).1
    rw [he,av_left] at hl
    rw [hp]
    exact hl
  apply grid_le
  intro i _
  have hl := (hi i).2
  rw [he,av_left] at hl
  rw [hp]
  exact hl

theorem time_secant (p : Dist Q) (H : Window W a b) (l : Valid L b) (r : Valid K b)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (hst : s ≤ t) (N : ℕ) [NeZero N] (n : ℕ) [NeZero n] :
    s * av (smoothed p n W (t-s) L K N h) (gain (graphUnit W)) ≤
      avgFree p n W t L K N h - avgFree p n W (t-s) L K N h := by
  have u := graph_valid (V := Fin n) H.one H.bound zero_le_one
  have he := (pin_secant (N := N) (full_valid l H.bound (sub_nonneg.mpr hst))
    r H.high hh u (iid p n) hs).1
  dsimp only at he
  rw [← full_time,sub_add_cancel,av_gain_graph,mul_one] at he
  rw [avgFree,avgFree,← sub_div,le_div_iff₀ (cast_pos n),mul_assoc,mul_comm _ (n:ℝ)]
  exact he

theorem site_secant (p : Dist Q) (H : Window W a b) (l : Valid L b) (r : Valid K b)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hv : v ∈ box Q 0 b) (hs : 0 ≤ s)
    (N : ℕ) [NeZero N] (n : ℕ) [NeZero n] :
    avgFree p n W t (L + s • point v) K N h - avgFree p n W t L K N h ≤
      s * probe (pooled p (smoothed p n W t (L + s • point v) K N h)) v := by
  have u := (Valid.point H.one hv).sites_valid n
  have he := (pin_secant (N := N) (full_valid l H.bound ht) r H.high hh u (iid p n) hs).2
  dsimp only at he
  rw [← sites_scale,← full_plus,av_gain_site p] at he
  rw [avgFree,avgFree,← sub_div,div_le_iff₀ (cast_pos n),mul_assoc,mul_comm _ (n:ℝ)]
  exact he

variable {Z : Type} [TopologicalSpace Z] {G : Z → Rate Q} {u : Z → ℝ}

theorem Varies.pinned_var {Y : Z → Rate (Config Q n)} (r : Varies Y)
    (l : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h) (N i : ℕ) :
    Varies fun z => pinned (Y z) K N h i :=
  by
    intro A _ a f ha hf
    exact (r ha hf).add (((exposure_valid l hb hh N i).sites_valid n).fixed ha hf)

theorem pinned_full_var (n N i : ℕ) (g : Varies G) (hu : Continuous u)
    (r : Valid K b) (hb : 2 ≤ b) (hh : 0 ≤ h) (W : (Fin k → Q) → ℝ) :
    Varies fun z => pinned (full n W (u z) (G z)) K N h i := by
  have v : Varies fun z => full n W (u z) (G z) := by
    intro _ _ _ _ ha hf
    exact Varies.full_var @g n W hu ha hf
  intro _ _ _ _ ha hf
  exact Varies.pinned_var @v r hb hh N i ha hf

theorem avgFree_ct (p : Dist Q) (n N : ℕ) [NeZero n] (H : Window W a b)
    (g : Varies G) (l : ∀ z, Valid (G z) b) (hu : Continuous u) (ht : ∀ z, 0 ≤ u z)
    (r : Valid K b) (hh : 0 ≤ h) :
    Continuous fun z => avgFree p n W (u z) (G z) K N h := by
  unfold avgFree avgCost grid
  refine Continuous.div_const (Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _) _
  have v : Varies fun z => pinned (full n W (u z) (G z)) K N h i := by
    intro _ _ _ _ ha hf
    exact pinned_full_var n N i @g hu r H.high hh W ha hf
  exact Varies.cost_ct @v
    (fun z => pinned_valid (full_valid (l z) H.bound (ht z)) r H.high hh N i) continuous_const

theorem smoothed_ct (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N] (H : Window W a b)
    (g : Varies G) (l : ∀ z, Valid (G z) b) (hu : Continuous u) (ht : ∀ z, 0 ≤ u z)
    (r : Valid K b) (hh : 0 ≤ h) :
    Continuous fun z => smoothed p n W (u z) (G z) K N h := by
  unfold smoothed smooth
  refine gridLaw_ct _ _ fun i => ?_
  have v : Varies fun z => pinned (full n W (u z) (G z)) K N h i := by
    intro _ _ _ _ ha hf
    exact pinned_full_var n N i @g hu r H.high hh W ha hf
  exact Varies.update_ct @v
    (fun z => pinned_valid (full_valid (l z) H.bound (ht z)) r H.high hh N i) continuous_const

end
end Selection

