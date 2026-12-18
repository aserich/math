import Selection.Nonnegative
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
theorem base_le_avg (p : Selection.Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (bx : Valid X b) (H : Window W a b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    free p n W t X / n ≤ avgFree p n W t X K N h := by
  rw [free,avgFree,avgCost]
  apply div_le_div_of_nonneg_right _ (cast_pos n).le
  refine (grid_const N _).symm.trans_le (grid_le fun i _ => ?_)
  exact (full_valid bx H.bound ht).cost_mono
    ((exposure_valid r H.high hh N i).sites_valid _) _

theorem avg_le_base (p : Selection.Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (bx : Valid X b) (H : Window W a b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hc : 0 ≤ C) (hC : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    avgFree p n W t X K N h ≤ free p n W t X / n + C * (h * (Fintype.card Q + mass K)) := by
  rw [free,avgFree,avgCost,div_le_iff₀ (cast_pos n),add_mul,div_mul_cancel₀ _ (cast_pos n).ne']
  refine grid_bound fun i hi => ?_
  have l := full_valid (n := n) bx H.bound ht
  have he := l.cost_add_le ((exposure_valid r H.high hh N i).sites_valid n) (iid p n) hC
  rw [sites_mass,mul_left_comm C,mul_comm (n:ℝ)] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exposure_mass r hh i hi.le) hc) (cast_pos n).le))
structure Touch (X : Rate Q) (p : Selection.Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ)
    (V : J → Q → ℝ) (N : ℕ) (h ε T M t : ℝ) (x : J → ℝ) (μ : Trial Q) : Prop where
  time : t ∈ Set.Icc (0:ℝ) T
  coord : x ∈ box J 0 M
  fixed : response p W t (X + probes V x) μ = μ
  pos : -(ε * mass X) < excess p n W (netRate V) N h ε t (X + probes V x) μ
  largest : ∀ s ∈ Set.Icc (0:ℝ) T, ∀ y ∈ box J 0 M, ∀ ν,
    response p W s (X + probes V y) ν = ν →
    excess p n W (netRate V) N h ε s (X + probes V y) ν ≤
    excess p n W (netRate V) N h ε t (X + probes V x) μ

variable [NeZero n] [NeZero N] {x : J → ℝ}

set_option maxHeartbeats 1600000 in
omit [NeZero N] in
theorem touch_exists (bx : Marked X a b) (g : Mesh V a b ε) (H : Window W a b)
    (hh : 0 ≤ h) (ht : 0 ≤ T) (hM : 0 ≤ M) (hm : response p W T X μ = μ)
    (hpos : -(ε * mass X) < excess p n W (netRate V) N h ε T X μ) :
    ∃ t x ν, Touch X p n W V N h ε T M t x ν := by
  let Z := Domain Q J T M
  let G := fun z : Z => X + probes V (Domain.coord z)
  have gr : Varies G := by
    intro _ _ _ _ ha hf
    exact (bx.toValid.fixed ha hf).add (probes_var V Domain.coord_ct ha hf)
  have gl : ∀ z, Valid (G z) b := fun z => bx.toValid.plus (g.probes_marked H (Domain.coord_mem z)).toValid
  have rt : Continuous (Domain.time : Z → ℝ) := Domain.time_ct
  have tl : ∀ z : Z, 0 ≤ Domain.time z := fun z => (Domain.time_mem z).1
  have hc := response_ct p rt continuous_const Domain.law_ct @gr gl (fun _ => H.bound) tl
  have hv := value_ct p rt continuous_const Domain.law_ct @gr gl (fun _ => H.bound) tl
  have hf := avgFree_ct p n N H @gr gl rt tl (g.marked H.pos.le H.one).toValid hh
  have hw : Continuous fun z : Z => mass (G z) := Varies.ct @gr continuous_const
  let F := fun z : Z => excess p n W (netRate V) N h ε (Domain.time z) (G z) (Domain.law z)
  have hF : Continuous F :=
    ((hv.sub hf).sub (continuous_const.mul rt)).sub (continuous_const.mul hw)
  let z₀ : Z := Domain.pack (t := T) ⟨ht,le_rfl⟩ (x := 0) (fun _ => ⟨le_rfl,hM⟩) μ
  have he : G z₀ = X := by exact (congrArg (X + ·) (probes_zero V)).trans (add_zero X)
  have hz : response p W (Domain.time z₀) (G z₀) (Domain.law z₀) = Domain.law z₀ := by
    rw [he]
    exact hm
  obtain ⟨z,hz',hmax⟩ := (isClosed_eq hc Domain.law_ct).isCompact.exists_isMaxOn
    ⟨z₀,hz⟩ hF.continuousOn
  have he' : -(ε * mass X) < F z₀ := by unfold F; rw [he]; exact hpos
  refine ⟨Domain.time z,Domain.coord z,Domain.law z,Domain.time_mem z,Domain.coord_mem z,
    hz',he'.trans_le (hmax hz),?_⟩
  intro s hs y hy ν hν
  exact hmax (a := Domain.pack hs hy ν) hν

theorem Touch.interior (u : Touch X p n W V N h ε T M t x μ)
    (bx : Marked X a b) (g : Mesh V a b ε) (H : Window W a b) (hk : 1 ≤ k)
    (hh : 0 ≤ h) (he : 0 < ε) (hc : 0 ≤ C) (hC : ∀ y ∈ Set.Icc 0 b, phi y ≤ C)
    (hM : C * (T * k) ≤ ε*M) : 0 < t ∧ mass (probes V x) < M := by
  have l := (bx.toValid.plus (g.probes_marked H u.coord).toValid)
  have r := (g.marked H.pos.le H.one).toValid
  have hl := cost_le_avg p n N H l r u.time.1 hh
  have hv := value_upper hk l H.bound u.time.1 p μ hC
  have hp := u.pos
  rw [excess,mass_add] at hp
  have hz := mul_nonneg (penalty_pos k he).le u.time.1
  constructor
  · have hb := mul_nonneg he.le (g.probes_marked H u.coord).toValid.mass_nn
    exact u.time.1.lt_of_ne (by
      intro h0
      have he0 : C * (t * k) = 0 := by rw [← h0]; ring
      linarith)
  apply lt_of_mul_lt_mul_left _ he.le
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    u.time.2 (Nat.cast_nonneg k)) hc
  linarith

theorem Touch.time_slope (u : Touch X p n W V N h ε T M t x μ)
    (bx : Marked X a b) (g : Mesh V a b ε) (H : Window W a b) (hh : 0 ≤ h) (ht : 0 < t) :
    av (smoothed p n W t (X + probes V x) (netRate V) N h) (gain (graphUnit W)) +
      penalty k ε ≤ energy W μ := by
  refine backward_slope H (bx.toValid.plus (g.probes_marked H u.coord).toValid) (g.marked H.pos.le H.one).toValid
    hh ht u.fixed ?_
  intro s hs ν hn
  have hc := u.largest (t-s) ⟨sub_nonneg.mpr hs.2,(sub_le_self t hs.1.le).trans u.time.2⟩
    x u.coord ν hn
  unfold excess at hc
  linarith

theorem Touch.probe_slope (u : Touch X p n W V N h ε T M t x μ)
    (bx : Marked X a b) (g : Mesh V a b ε) (H : Window W a b) (hh : 0 ≤ h) (hx : mass (probes V x) < M)
    (j : J) : probe μ (V j) ≤ probe (pooled p
      (smoothed p n W t (X + probes V x) (netRate V) N h)) (V j) + ε := by
  refine forward_slope H (bx.toValid.plus (g.probes_marked H u.coord).toValid) (g.marked H.pos.le H.one).toValid
    hh u.time.1 u.fixed (H.nn_box (g.mem j)) (sub_pos.mpr hx) ?_
  intro s hs ν hn
  obtain ⟨y,hy,he⟩ := probes_shift u.coord V j hs
  have hc := u.largest t u.time y hy ν (by rw [he,← add_assoc]; exact hn)
  rw [excess,excess,he,← add_assoc,mass_add,mass_smul,mass_point] at hc
  linarith

theorem base_lower
    (bx : Marked X a b) (H : Window W a b) (g : Mesh V a b ε) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hh : 0 ≤ h) (he : 0 < ε) (hc : 0 ≤ C)
    (hC : ∀ y ∈ Set.Icc 0 b, phi y ≤ C) (hM : 0 ≤ M) (hcap : C * (T * k) ≤ ε*M)
    (hn : NoContact p n W V T (mass X + Fintype.card J * M) a b h ε N)
    (hm : response p W T X μ = μ) :
    value p W T X μ ≤ avgFree p n W T X (netRate V) N h + penalty k ε * T := by
  by_contra! hpos
  have hp : -(ε * mass X) < excess p n W (netRate V) N h ε T X μ := by
    rw [excess]
    linarith
  obtain ⟨t,x,ν,u⟩ := touch_exists bx g H hh ht hM hm hp
  obtain ⟨ht',hx⟩ := u.interior bx g H hk hh he hc hC hcap
  have hlt := hn t _ (bx.plus (g.probes_marked H u.coord)) (add_le_add le_rfl (probes_le u.coord V)) u.time ν
    (u.probe_slope bx g H hh hx)
  exact (not_lt.mpr (u.time_slope bx g H hh ht')) hlt

/-- The lower estimate is simultaneous over all solutions at the target. -/
theorem lower (bx : Marked X a b) (H : Window W a b) (hk : 1 ≤ k)
    (p : Selection.Dist Q) (ht : 0 ≤ T) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ μ, response p W T X μ = μ →
      value p W T X μ < free p n W T X / n + δ := by
  obtain ⟨C,hc,hC⟩ := phi_cap b
  have hd' : 0 < δ/2 := by positivity
  obtain ⟨e,he,hsmall⟩ := scale_small ((6*(k:ℝ)+2)*T) hd'
  obtain ⟨m,V,g⟩ := exists_mesh Q b H.pos he
  let M := C * (T*k) / e
  have hM : 0 ≤ M := by unfold M; positivity
  have hm : C * (T * k) ≤ e*M := (mul_div_cancel₀ _ he.ne').ge
  obtain ⟨h,hh,hl⟩ := scale_small (C * (Fintype.card Q + mass (netRate V))) hd'
  obtain ⟨r,hr,hu⟩ := g.no_contact H p T (mass X + Fintype.card (Fin m) * M) hh he
  let : NeZero r := ⟨hr⟩
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hn' μ hμ
  let : NeZero n := ⟨hn'.ne'⟩
  have h1 := base_lower bx H g hk ht hh.le he hc.le hC hM hm hn hμ
  have h2 := avg_le_base p n (r*n) bx.toValid H (g.marked H.pos.le H.one).toValid ht hh.le hc.le hC
  unfold penalty at h1
  linarith
end Sparse.Side
