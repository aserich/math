module
public import Optimizers.AtSite

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable {ρ : Trial (Config Q n)}

def stateAt (L : Rate Q) (p : Dist Q) (W : Config Q k → ℝ) (T : ℝ) (n : ℕ) (z : ℝ) :=
  ensemble p n W (earlier k T n) (L + side Q z)

def gridAt (L : Rate Q) (p : Dist Q) (W : Config Q k → ℝ) (T h : ℝ) (N n : ℕ) :=
  grid N (fun i => free p n W T (L + side Q (dose N h i)))

theorem gridAt_eq (p : Dist Q) (W : Config Q k → ℝ) (T h : ℝ) (N n : ℕ) :
    gridAt L p W T h N n / n = avgFree p n W T L 0 N h := by
  simp only [avgFree_eq,exposure,add_zero,gridAt,side]

theorem average_base (L : Rate Q) (p : Dist Q) (W : Config Q k → ℝ) (T h : ℝ)
    (N n : ℕ) [NeZero N] {f : Dist (Config Q n) → ℝ} (hf : Continuous f) :
    grid N (fun i => av (stateAt L p W T n (dose N h i)) f) =
    av (smoothed p n W (earlier k T n) L 0 N h) f := by
  simp only [smoothed,smooth,av_gridLaw _ _ _ hf,pinned_full,exposure,add_zero,
    stateAt,ensemble,side]

variable [NeZero n]

def incrementAt (L : Rate Q) (W : Config Q k → ℝ) (n : ℕ) [NeZero n] (T b opt C : ℝ)
    (ρ : Trial (Config Q n)) :=
  opt + correction k T n * av ρ (fun q => energy W (empirical q)) +
    C * (1/((n:ℝ)+1) + av ρ (bridgeRoot W b (cap L k T) T (repeats k T n))) -
    correction k T n * av ρ (gain (graphUnit W))

theorem average_cost (l₀ : Valid L b) (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hz : 0 ≤ z) (hΨ : Centered Ψ)
    (hl : localAt L (n := n) p W T z b opt C Ψ) :
    free p (n+1) W T (L + side Q z) - free p n W T (L + side Q z) ≤
      incrementAt L W n T b opt C (stateAt L p W T n z) := by
  have l := l₀.plus (side_valid Q H.high hz)
  have u := H.addition_valid hk ht l n
  let ρ := stateAt L p W T n z
  have hf := addTest_ct p u hΨ.ct
  have hg : Continuous fun q : Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hd := bridgeRoot_ct (n := n) W b (cap L k T) T (repeats k T n)
  have he : Continuous fun q => correction k T n * energy W (empirical q) :=
    continuous_const.mul hg
  have hr : Continuous fun q : Dist (Config Q n) =>
      1/((n:ℝ)+1) + bridgeRoot W b (cap L k T) T (repeats k T n) q :=
    continuous_const.add hd
  have hw : Continuous fun q => opt + addTest p (addition n W T (L + side Q z)) Ψ q :=
    continuous_const.add hf
  have hx : Continuous fun q => opt + addTest p (addition n W T (L + side Q z)) Ψ q +
      correction k T n * energy W (empirical q) := hw.add he
  have hy : Continuous fun q : Dist (Config Q n) =>
      C * (1/((n:ℝ)+1) + bridgeRoot W b (cap L k T) T (repeats k T n) q) :=
    continuous_const.mul hr
  have ha := av_mono ρ (addCost_ct p u) (hx.add hy) hl
  change av ρ (addCost p (addition n W T (L + side Q z))) ≤
    av ρ (fun q => opt + addTest p (addition n W T (L + side Q z)) Ψ q +
      correction k T n * energy W (empirical q) +
      C * (1/((n:ℝ)+1) + bridgeRoot W b (cap L k T) T (repeats k T n) q)) at ha
  have hz' : av ρ (addTest p (addition n W T (L + side Q z)) Ψ) = 0 :=
    insertion_zero H hk p ht l n hΨ
  rw [av_add ρ hx hy,av_add ρ hw he,av_add ρ continuous_const hf,av_const,hz',add_zero,
    av_left,av_left,av_add ρ continuous_const hd,av_const] at ha
  exact (increment_le H hk p ht l n).trans (sub_le_sub ha le_rfl)

theorem average_transfer (L : Rate Q) (H : Window W a b) (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (T b' opt C h : ℝ) :
    grid N (fun i => incrementAt L W n T b' opt C (stateAt L p W T n (dose N h i))) =
      incrementAt L W n T b' opt C (smoothed p n W (earlier k T n) L 0 N h) := by
  have hc : Continuous fun q : Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hg : Continuous (gain (graphUnit (V := Fin n) W)) :=
    (graphUnit_valid H.one H.bound).gain_ct
  unfold incrementAt
  rw [grid_sub,grid_add,grid_add,grid_const,grid_left,grid_left,grid_left,grid_add,grid_const,
    average_base L _ _ _ _ _ _ hc,average_base L _ _ _ _ _ _ hg,average_base L _ _ _ _ _ _ (bridgeRoot_ct _ _ _ _ _)]

end
end Selection.Optimizers
