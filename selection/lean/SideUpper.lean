import SideLower
import SideCenter
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sparse.Side


variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Selection.Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Selection.Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}
variable {ε z r d opt : ℝ} {Ψ : Statistic Q} {N : ℕ}

variable {X : Rate Q} {J : Type} [Fintype J] {V : J → Q → ℝ} {μ ν : Trial Q}
def ambient (X : Rate Q) (p : Selection.Dist Q) (W : Config Q k → ℝ) (T : ℝ) (n : ℕ) (z : ℝ) :=
  ensemble p n W (earlier k T n) (X + side Q z)

def sumGrid (X : Rate Q) (p : Selection.Dist Q) (W : Config Q k → ℝ) (T h : ℝ) (N n : ℕ) :=
  grid N (fun i => free p n W T (X + side Q (dose N h i)))

theorem sumGrid_eq (X : Rate Q) (p : Selection.Dist Q) (W : Config Q k → ℝ) (T h : ℝ) (N n : ℕ) :
    sumGrid X p W T h N n / n = avgFree p n W T X 0 N h := by
  simp only [avgFree_eq,exposure,add_zero,sumGrid,side]

theorem ambient_mean (X : Rate Q) (p : Selection.Dist Q) (W : Config Q k → ℝ) (T h : ℝ)
    (N n : ℕ) [NeZero N] {f : Selection.Dist (Config Q n) → ℝ} (hf : Continuous f) :
    grid N (fun i => av (ambient X p W T n (dose N h i)) f) =
    av (smoothed p n W (earlier k T n) X 0 N h) f := by
  simp only [smoothed,smooth,av_gridLaw _ _ _ hf,pinned_full,exposure,add_zero,
    ambient,ensemble,side]

section
variable [NeZero n]

def incrementBound (X : Rate Q) (W : Config Q k → ℝ) (n : ℕ) [NeZero n] (T b opt C : ℝ)
    (ρ : Trial (Config Q n)) :=
  opt + correction k T n * av ρ (fun q => energy W (empirical q)) +
    C * (1/((n:ℝ)+1) + av ρ (bridgeRoot W b (budget X k T) T (repeats k T n))) -
    correction k T n * av ρ (gain (graphUnit W))

theorem mean_costX (bx : Valid X b) (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hz : 0 ≤ z) (hΨ : Centered Ψ)
    (hl : control X (n := n) p W T z b opt C Ψ) :
    free p (n+1) W T (X + side Q z) - free p n W T (X + side Q z) ≤
      incrementBound X W n T b opt C (ambient X p W T n z) := by
  have l := bx.plus (side_valid Q H.high hz)
  have u := H.addition_valid hk ht l n
  let ρ := ambient X p W T n z
  have hf := addTest_ct p u hΨ.ct
  have hg : Continuous fun q : Selection.Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hd := bridgeRoot_ct (n := n) W b (budget X k T) T (repeats k T n)
  have he : Continuous fun q => correction k T n * energy W (empirical q) :=
    continuous_const.mul hg
  have hr : Continuous fun q : Selection.Dist (Config Q n) =>
      1/((n:ℝ)+1) + bridgeRoot W b (budget X k T) T (repeats k T n) q :=
    continuous_const.add hd
  have hw : Continuous fun q => opt + addTest p (addition n W T (X + side Q z)) Ψ q :=
    continuous_const.add hf
  have hx : Continuous fun q => opt + addTest p (addition n W T (X + side Q z)) Ψ q +
      correction k T n * energy W (empirical q) := hw.add he
  have hy : Continuous fun q : Selection.Dist (Config Q n) =>
      C * (1/((n:ℝ)+1) + bridgeRoot W b (budget X k T) T (repeats k T n) q) :=
    continuous_const.mul hr
  have ha := av_mono ρ (addCost_ct p u) (hx.add hy) hl
  change av ρ (addCost p (addition n W T (X + side Q z))) ≤
    av ρ (fun q => opt + addTest p (addition n W T (X + side Q z)) Ψ q +
      correction k T n * energy W (empirical q) +
      C * (1/((n:ℝ)+1) + bridgeRoot W b (budget X k T) T (repeats k T n) q)) at ha
  have hz' : av ρ (addTest p (addition n W T (X + side Q z)) Ψ) = 0 :=
    insertion_zero H hk p ht l n hΨ
  rw [av_add ρ hx hy,av_add ρ hw he,av_add ρ continuous_const hf,av_const,hz',add_zero,
    av_left,av_left,av_add ρ continuous_const hd,av_const] at ha
  exact (increment_le H hk p ht l n).trans (sub_le_sub ha le_rfl)

theorem mean_transferX (X : Rate Q) (H : Window W a b) (p : Selection.Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (T b' opt C h : ℝ) :
    grid N (fun i => incrementBound X W n T b' opt C (ambient X p W T n (dose N h i))) =
      incrementBound X W n T b' opt C (smoothed p n W (earlier k T n) X 0 N h) := by
  have hc : Continuous fun q : Selection.Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hg : Continuous (gain (graphUnit (V := Fin n) W)) :=
    (graphUnit_valid H.one H.bound).gain_ct
  unfold incrementBound
  rw [grid_sub,grid_add,grid_add,grid_const,grid_left,grid_left,grid_left,grid_add,grid_const,
    ambient_mean X _ _ _ _ _ _ hc,ambient_mean X _ _ _ _ _ _ hg,ambient_mean X _ _ _ _ _ _ (bridgeRoot_ct _ _ _ _ _)]

end
def decay (X : Rate Q) (k : ℕ) (T a b h C : ℝ) (n : ℕ) :=
  correction k T n * timeError Q k a b (depError Q h n) +
  C * (1/((n:ℝ)+1) + rootBound Q k b (budget X k T) T h n)

theorem decay_small (X : Rate Q) (hk : 1 ≤ k) (T a b h C : ℝ) :
    Tendsto (decay X k T a b h C) atTop (𝓝 0) := by
  have ht := (correction_limit hk T).mul (small_timeError Q k a b h)
  have he := one_over_succ.add (rootBound_small Q hk b (budget X k T) T h)
  simpa only [add_zero,mul_zero] using! ht.add (he.const_mul C)

theorem transfer_boundX [NeZero n] (X : Rate Q) (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hc : 0 ≤ C) (opt : ℝ) (hd : WeakDep ρ (depError Q h n)) :
    incrementBound X W n T b opt C ρ ≤ opt + decay X k T a b h C n := by
  have hr : 0 ≤ repeats k T n := (H.rest_valid hk ht n).mass_nn.trans_eq (rest_mass n W T)
  have hx := mul_le_mul_of_nonneg_left (hd.time H) (correction_nn k n ht)
  have hy := mul_le_mul_of_nonneg_left (hd.bridgeRoot_le H (budget X k T) ht hr) hc
  unfold incrementBound decay rootBound
  linarith

theorem grid_incrementX [NeZero n] [NeZero N] (bx : Valid X b) (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hh : 0 < h) (hc : 0 ≤ C) (hn : n ≤ N)
    (hΨ : Centered Ψ) (hl : ∀ z ∈ Set.Icc (0:ℝ) h, control X (n := n) p W T z b opt C Ψ) :
    sumGrid X p W T h N (n+1) - sumGrid X p W T h N n ≤
      opt + decay X k T a b h C n := by
  have h1 (i) (hi : i < N) := mean_costX bx H hk ht (dose_nn N hh.le i) hΨ
    (hl _ ⟨dose_nn N hh.le i,dose_le hh.le hi.le⟩)
  have ha := grid_le h1
  rw [grid_sub,mean_transferX X H] at ha
  have hd : WeakDep (smoothed p n W (earlier k T n) X 0 N h) (depError Q h n) :=
    smooth_dep (full_valid bx H.bound (earlier_mem _ _ ht).1)
      (Valid.zero H.one) H.high hh hn _
  exact ha.trans (transfer_boundX X H hk ht hc opt hd)

theorem increments (bx : Valid X b) (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T X opt) (he : 0 < ε) :
    ∃ h ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ n in atTop, ∀ N ≥ n,
      sumGrid X p W T h N (n+1) - sumGrid X p W T h N n ≤ opt + ε := by
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨Ψ,hΨ,h,hh,C,hC,hg⟩ := control_interval bx H hk ht ho h4
  have hd := (decay_small X hk T a b h C).eventually (ge_mem_nhds h4)
  refine ⟨h,hh,?_⟩
  filter_upwards [hg,hd,eventually_gt_atTop 0] with n hn hδ hn' N hN
  let : NeZero n := ⟨hn'.ne'⟩
  let : NeZero N := ⟨(hn'.trans_le hN).ne'⟩
  exact (grid_incrementX bx H hk ht hh.1 hC hN hΨ hn).trans (by linarith)
theorem cap (bx : Valid X b) (H : Window W a b) (p : Selection.Dist Q)
    (ht : 0 ≤ T) (hh : h ∈ Set.Ioc (0:ℝ) 1) (m : ℕ) [NeZero m] :
    ∃ B, ∀ N, m ≤ N → sumGrid X p W T h N m ≤ B := by
  obtain ⟨C,hC,hc⟩ := phi_cap b
  refine ⟨C * (m * (T + (mass X + Fintype.card Q))),?_⟩
  intro N hN
  let : NeZero N := ⟨((Nat.pos_of_ne_zero (NeZero.ne m)).trans_le hN).ne'⟩
  refine grid_bound fun i hi => ?_
  have l := bx.plus (side_valid Q H.high (dose_nn N hh.1.le i))
  have he := (full_valid (n := m) l H.bound ht).cost_bound (iid p m) hc
  rw [full_mass,mass_add,side_mass] at he
  refine he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (Nat.cast_nonneg _)) hC.le)
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) ((dose_le hh.1.le hi.le).trans hh.2))

/-- The same grid is used for every increment, but varies with the final size. -/
theorem upper (bx : Valid X b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T X opt) (he : 0 < ε) :
    ∀ᶠ n in atTop, free p n W T X / n < opt + ε := by
  have h2 : 0 < ε/2 := by positivity
  obtain ⟨h,hh,hi⟩ := increments bx H hk ht ho h2
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hi.and (eventually_gt_atTop 0))
  have hm' : 0 < m := (hm m le_rfl).2
  let : NeZero m := ⟨hm'.ne'⟩
  obtain ⟨B,hB⟩ := cap bx H p ht hh m
  have hd : Tendsto (fun n : ℕ => (B - m * (opt + ε/2)) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually (gt_mem_nhds h2),eventually_ge_atTop m] with N hδ hN
  let : NeZero N := ⟨(hm'.trans_le hN).ne'⟩
  have hn := cast_pos N
  have hx := (div_lt_iff₀ hn).mp hδ
  have ht' := sum_increments (F := sumGrid X p W T h) (a := opt+ε/2) hN
    (fun n hn' => (hm n hn').1)
  have he' := base_le_avg p N N bx H (Valid.zero H.one) ht hh.1.le
  rw [← sumGrid_eq] at he'
  exact he'.trans_lt ((div_lt_iff₀ hn).mpr (by linarith [hB N hN]))
end Sparse.Side
