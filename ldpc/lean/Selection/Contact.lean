module
public import Selection.Coordinates

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

structure Contact (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ)
    (V : J → Q → ℝ) (N : ℕ) (h ε T M t : ℝ) (x : J → ℝ) (μ : Trial Q) : Prop where
  time : t ∈ Set.Icc (0:ℝ) T
  coord : x ∈ box J 0 M
  fixed : response p W t (probes V x) μ = μ
  pos : 0 < excess p n W (netRate V) N h ε t (probes V x) μ
  largest : ∀ s ∈ Set.Icc (0:ℝ) T, ∀ y ∈ box J 0 M, ∀ ν,
    response p W s (probes V y) ν = ν →
    excess p n W (netRate V) N h ε s (probes V y) ν ≤
    excess p n W (netRate V) N h ε t (probes V x) μ

variable [NeZero n] [NeZero N] {x : J → ℝ}

set_option maxHeartbeats 1600000 in
omit [NeZero N] in
theorem contact_exists (g : Mesh V a b ε) (H : Window W a b)
    (hh : 0 ≤ h) (ht : 0 ≤ T) (hM : 0 ≤ M) (hm : response p W T 0 μ = μ)
    (hpos : 0 < excess p n W (netRate V) N h ε T 0 μ) :
    ∃ t x ν, Contact p n W V N h ε T M t x ν := by
  let Z := Domain Q J T M
  let G := fun z : Z => probes V (Domain.coord z)
  have gr : Varies G := by
    intro _ _ _ _ ha hf
    exact probes_var V Domain.coord_ct ha hf
  have gl : ∀ z, Valid (G z) b := fun z => (g.probes_marked H (Domain.coord_mem z)).toValid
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
  have he : G z₀ = 0 := probes_zero V
  have hz : response p W (Domain.time z₀) (G z₀) (Domain.law z₀) = Domain.law z₀ := by
    rw [he]
    exact hm
  obtain ⟨z,hz',hmax⟩ := (isClosed_eq hc Domain.law_ct).isCompact.exists_isMaxOn
    ⟨z₀,hz⟩ hF.continuousOn
  have he' : 0 < F z₀ := by unfold F; rw [he]; exact hpos
  refine ⟨Domain.time z,Domain.coord z,Domain.law z,Domain.time_mem z,Domain.coord_mem z,
    hz',he'.trans_le (hmax hz),?_⟩
  intro s hs y hy ν hν
  exact hmax (a := Domain.pack hs hy ν) hν

theorem Contact.interior (u : Contact p n W V N h ε T M t x μ)
    (g : Mesh V a b ε) (H : Window W a b) (hk : 1 ≤ k)
    (hh : 0 ≤ h) (he : 0 < ε) (hc : 0 ≤ C) (hC : ∀ y ∈ Set.Icc 0 b, phi y ≤ C)
    (hM : C * (T * k) ≤ ε*M) : 0 < t ∧ mass (probes V x) < M := by
  have l := (g.probes_marked H u.coord).toValid
  have r := (g.marked H.pos.le H.one).toValid
  have hl := cost_le_avg p n N H l r u.time.1 hh
  have hv := value_upper hk l H.bound u.time.1 p μ hC
  have hp := u.pos
  unfold excess at hp
  have hz := mul_nonneg (penalty_pos k he).le u.time.1
  constructor
  · have hb := mul_nonneg he.le l.mass_nn
    exact u.time.1.lt_of_ne (by
      intro h0
      have he0 : C * (t * k) = 0 := by rw [← h0]; ring
      linarith)
  apply lt_of_mul_lt_mul_left _ he.le
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    u.time.2 (Nat.cast_nonneg k)) hc
  linarith

theorem Contact.time_slope (u : Contact p n W V N h ε T M t x μ)
    (g : Mesh V a b ε) (H : Window W a b) (hh : 0 ≤ h) (ht : 0 < t) :
    av (smoothed p n W t (probes V x) (netRate V) N h) (gain (graphUnit W)) +
      penalty k ε ≤ energy W μ := by
  refine backward_slope H (g.probes_marked H u.coord).toValid (g.marked H.pos.le H.one).toValid
    hh ht u.fixed ?_
  intro s hs ν hn
  have hc := u.largest (t-s) ⟨sub_nonneg.mpr hs.2,(sub_le_self t hs.1.le).trans u.time.2⟩
    x u.coord ν hn
  unfold excess at hc
  linarith

theorem Contact.probe_slope (u : Contact p n W V N h ε T M t x μ)
    (g : Mesh V a b ε) (H : Window W a b) (hh : 0 ≤ h) (hx : mass (probes V x) < M)
    (j : J) : probe μ (V j) ≤ probe (pooled p
      (smoothed p n W t (probes V x) (netRate V) N h)) (V j) + ε := by
  refine forward_slope H (g.probes_marked H u.coord).toValid (g.marked H.pos.le H.one).toValid
    hh u.time.1 u.fixed (H.nn_box (g.mem j)) (sub_pos.mpr hx) ?_
  intro s hs ν hn
  obtain ⟨y,hy,he⟩ := probes_shift u.coord V j hs
  have hc := u.largest t u.time y hy ν (by rw [he]; exact hn)
  rw [excess,excess,he,mass_add,mass_smul,mass_point] at hc
  linarith

end
end Selection

