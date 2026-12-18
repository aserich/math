module
public import Selection.GridStep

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

theorem sum_increments {F : ℕ → ℕ → ℝ} {a : ℝ} (hm : m ≤ N)
    (h : ∀ n ≥ m, ∀ N ≥ n, F N (n+1) - F N n ≤ a) :
    F N N ≤ F N m + N * a - m * a := by
  have he (n : ℕ) (hn : m ≤ n) (hu : n ≤ N) : F N n - n*a ≤ F N m - m*a := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have he := (Nat.le_succ n).trans hu
      rw [Nat.cast_succ]
      linarith [ih he,h n hn N he]
  linarith [he N hm le_rfl]

theorem uniform_grid_cap (H : Window W a b) (p : Dist Q)
    (ht : 0 ≤ T) (hh : h ∈ Set.Ioc (0:ℝ) 1) (m : ℕ) [NeZero m] :
    ∃ B, ∀ N, m ≤ N → gridTotal p W T h N m ≤ B := by
  obtain ⟨C,hC,hc⟩ := phi_cap b
  refine ⟨C * (m * (T + Fintype.card Q)),?_⟩
  intro N hN
  let : NeZero N := ⟨((Nat.pos_of_ne_zero (NeZero.ne m)).trans_le hN).ne'⟩
  refine grid_bound fun i hi => ?_
  have l := side_valid Q H.high (dose_nn N hh.1.le i)
  have he := (full_valid (n := m) l H.bound ht).cost_bound (iid p m) hc
  rw [full_mass,side_mass] at he
  refine he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (Nat.cast_nonneg _)) hC.le)
  exact mul_le_of_le_one_left (by positivity) ((dose_le hh.1.le hi.le).trans hh.2)

/-- The same grid is used for every increment, but varies with the final size. -/
theorem Window.upper (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T 0 opt) (he : 0 < ε) :
    ∀ᶠ n in atTop, density p W T n < opt + ε := by
  have h2 : 0 < ε/2 := by positivity
  obtain ⟨h,hh,hi⟩ := ho.increments H hk ht h2
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hi.and (eventually_gt_atTop 0))
  have hm' : 0 < m := (hm m le_rfl).2
  let : NeZero m := ⟨hm'.ne'⟩
  obtain ⟨B,hB⟩ := uniform_grid_cap H p ht hh m
  have hd : Tendsto (fun n : ℕ => (B - m * (opt + ε/2)) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually (gt_mem_nhds h2),eventually_ge_atTop m] with N hδ hN
  let : NeZero N := ⟨(hm'.trans_le hN).ne'⟩
  have hn := cast_pos N
  have hx := (div_lt_iff₀ hn).mp hδ
  have ht' := sum_increments (F := gridTotal p W T h) (a := opt+ε/2) hN
    (fun n hn' => (hm n hn').1)
  have he' := density_le_avg p N N H (Valid.zero H.one) ht hh.1.le
  rw [← gridTotal_eq] at he'
  exact he'.trans_lt ((div_lt_iff₀ hn).mpr (by linarith [hB N hN]))

theorem Window.limit (H : Window W a b) (hk : 1 ≤ k)
    (p : Dist Q) (ht : 0 ≤ T) : SelectionLimit p W T := by
  obtain ⟨c,ho⟩ := optimum_exists (Valid.zero H.one) H.bound ht p
  apply ho.selection H.bound H.one ht
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [H.upper hk ht ho he,H.lower hk p ht he] with n hu hl
  obtain ⟨μ,hm,hc,_⟩ := ho
  have h := hl μ hm
  rw [hc] at h
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end Selection

