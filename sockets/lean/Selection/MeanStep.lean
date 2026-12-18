module
public import Selection.Local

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

def baseState (p : Dist Q) (W : Config Q k → ℝ) (T : ℝ) (n : ℕ) (z : ℝ) :=
  ensemble p n W (earlier k T n) (side Q z)

def gridTotal (p : Dist Q) (W : Config Q k → ℝ) (T h : ℝ) (N n : ℕ) :=
  grid N (fun i => free p n W T (side Q (dose N h i)))

theorem gridTotal_eq (p : Dist Q) (W : Config Q k → ℝ) (T h : ℝ) (N n : ℕ) :
    gridTotal p W T h N n / n = avgFree p n W T 0 0 N h := by
  simp only [avgFree_eq,zero_add,exposure,add_zero,gridTotal,side]

theorem grid_base (p : Dist Q) (W : Config Q k → ℝ) (T h : ℝ)
    (N n : ℕ) [NeZero N] {f : Dist (Config Q n) → ℝ} (hf : Continuous f) :
    grid N (fun i => av (baseState p W T n (dose N h i)) f) =
    av (smoothed p n W (earlier k T n) 0 0 N h) f := by
  simp only [smoothed,smooth,av_gridLaw _ _ _ hf,pinned_full,zero_add,exposure,add_zero,
    baseState,ensemble,side]

variable [NeZero n]

def transferCost (W : Config Q k → ℝ) (n : ℕ) [NeZero n] (T b opt C : ℝ)
    (ρ : Trial (Config Q n)) :=
  opt + correction k T n * av ρ (fun q => energy W (empirical q)) +
    C * (1/((n:ℝ)+1) + av ρ (bridgeRoot W b (loadCap Q k T) T (repeats k T n))) -
    correction k T n * av ρ (gain (graphUnit W))

theorem mean_cost (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hz : 0 ≤ z) (hΨ : Centered Ψ)
    (hl : localBound (n := n) p W T z b opt C Ψ) :
    free p (n+1) W T (side Q z) - free p n W T (side Q z) ≤
      transferCost W n T b opt C (baseState p W T n z) := by
  have l := side_valid Q H.high hz
  have u := H.addition_valid hk ht l n
  let ρ := baseState p W T n z
  have hf := addTest_ct p u hΨ.ct
  have hg : Continuous fun q : Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hd := bridgeRoot_ct (n := n) W b (loadCap Q k T) T (repeats k T n)
  have he : Continuous fun q => correction k T n * energy W (empirical q) :=
    continuous_const.mul hg
  have hr : Continuous fun q : Dist (Config Q n) =>
      1/((n:ℝ)+1) + bridgeRoot W b (loadCap Q k T) T (repeats k T n) q :=
    continuous_const.add hd
  have hw : Continuous fun q => opt + addTest p (addition n W T (side Q z)) Ψ q :=
    continuous_const.add hf
  have hx : Continuous fun q => opt + addTest p (addition n W T (side Q z)) Ψ q +
      correction k T n * energy W (empirical q) := hw.add he
  have hy : Continuous fun q : Dist (Config Q n) =>
      C * (1/((n:ℝ)+1) + bridgeRoot W b (loadCap Q k T) T (repeats k T n) q) :=
    continuous_const.mul hr
  have ha := av_mono ρ (addCost_ct p u) (hx.add hy) hl
  change av ρ (addCost p (addition n W T (side Q z))) ≤
    av ρ (fun q => opt + addTest p (addition n W T (side Q z)) Ψ q +
      correction k T n * energy W (empirical q) +
      C * (1/((n:ℝ)+1) + bridgeRoot W b (loadCap Q k T) T (repeats k T n) q)) at ha
  have hz' : av ρ (addTest p (addition n W T (side Q z)) Ψ) = 0 :=
    insertion_zero H hk p ht l n hΨ
  rw [av_add ρ hx hy,av_add ρ hw he,av_add ρ continuous_const hf,av_const,hz',add_zero,
    av_left,av_left,av_add ρ continuous_const hd,av_const] at ha
  exact (increment_le H hk p ht l n).trans (sub_le_sub ha le_rfl)

theorem mean_transfer (H : Window W a b) (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (T b' opt C h : ℝ) :
    grid N (fun i => transferCost W n T b' opt C (baseState p W T n (dose N h i))) =
      transferCost W n T b' opt C (smoothed p n W (earlier k T n) 0 0 N h) := by
  have hc : Continuous fun q : Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hg : Continuous (gain (graphUnit (V := Fin n) W)) :=
    (graphUnit_valid H.one H.bound).gain_ct
  unfold transferCost
  rw [grid_sub,grid_add,grid_add,grid_const,grid_left,grid_left,grid_left,grid_add,grid_const,
    grid_base _ _ _ _ _ _ hc,grid_base _ _ _ _ _ _ hg,grid_base _ _ _ _ _ _ (bridgeRoot_ct _ _ _ _ _)]

end
end Selection

