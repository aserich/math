module
public import Optimizers.AtStep

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem free_le_avg (l : Valid L b) (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (H : Window W a b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    free p n W t L / n ≤ avgFree p n W t L K N h := by
  rw [avgFree,avgCost]
  apply div_le_div_of_nonneg_right _ (cast_pos n).le
  refine (grid_const N _).symm.trans_le (grid_le fun i _ => ?_)
  exact (full_valid l H.bound ht).cost_mono
    ((exposure_valid r H.high hh N i).sites_valid _) _

theorem uniformAt (l : Valid L b) (H : Window W a b) (p : Dist Q)
    (ht : 0 ≤ T) (hh : h ∈ Set.Ioc (0:ℝ) 1) (m : ℕ) [NeZero m] :
    ∃ B, ∀ N, m ≤ N → gridAt L p W T h N m ≤ B := by
  obtain ⟨C,hC,hc⟩ := phi_cap b
  refine ⟨C * (m * (T + (mass L + Fintype.card Q))),?_⟩
  intro N hN
  let : NeZero N := ⟨((Nat.pos_of_ne_zero (NeZero.ne m)).trans_le hN).ne'⟩
  refine grid_bound fun i hi => ?_
  have u := l.plus (side_valid Q H.high (dose_nn N hh.1.le i))
  have he := (full_valid (n := m) u H.bound ht).cost_bound (iid p m) hc
  rw [full_mass,mass_add,side_mass] at he
  refine he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (Nat.cast_nonneg _)) hC.le)
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left (by positivity) ((dose_le hh.1.le hi.le).trans hh.2)

/-- The same grid is used for every increment, but varies with the final size. -/
theorem finite_upper (l : Valid L b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T L opt) (he : 0 < ε) :
    ∀ᶠ n in atTop, free p n W T L / n < opt + ε := by
  have h2 : 0 < ε/2 := by positivity
  obtain ⟨h,hh,hi⟩ := increases l H hk ht ho h2
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hi.and (eventually_gt_atTop 0))
  have hm' : 0 < m := (hm m le_rfl).2
  let : NeZero m := ⟨hm'.ne'⟩
  obtain ⟨B,hB⟩ := uniformAt l H p ht hh m
  have hd : Tendsto (fun n : ℕ => (B - m * (opt + ε/2)) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually (gt_mem_nhds h2),eventually_ge_atTop m] with N hδ hN
  let : NeZero N := ⟨(hm'.trans_le hN).ne'⟩
  have hn := cast_pos N
  have hx := (div_lt_iff₀ hn).mp hδ
  have ht' := sum_increments (F := gridAt L p W T h) (a := opt+ε/2) hN
    (fun n hn' => (hm n hn').1)
  have he' := free_le_avg l p N N H (Valid.zero H.one) ht hh.1.le
  rw [← gridAt_eq] at he'
  exact he'.trans_lt ((div_lt_iff₀ hn).mpr (by linarith [hB N hN]))

end
end Selection.Optimizers
