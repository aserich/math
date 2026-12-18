module
public import Selection

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

set_option maxHeartbeats 1600000 in
theorem at_probe [NeZero n] {x : J → ℝ} (g : Mesh V a b ε) (H : Window W a b)
    (hh : 0 ≤ h) (ht : 0 ≤ T) (hx : x ∈ box J 0 M)
    (hm : response p W T (probes V x) μ = μ)
    (hpos : 0 < excess p n W (netRate V) N h ε T (probes V x) μ) :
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
  let z₀ : Z := Domain.pack (t := T) ⟨ht,le_rfl⟩ hx μ
  have hz : response p W (Domain.time z₀) (G z₀) (Domain.law z₀) = Domain.law z₀ := hm
  obtain ⟨z,hz',hmax⟩ := (isClosed_eq hc Domain.law_ct).isCompact.exists_isMaxOn
    ⟨z₀,hz⟩ hF.continuousOn
  have he' : 0 < F z₀ := hpos
  refine ⟨Domain.time z,Domain.coord z,Domain.law z,Domain.time_mem z,Domain.coord_mem z,
    hz',he'.trans_le (hmax hz),?_⟩
  intro s hs y hy ν hν
  exact hmax (a := Domain.pack hs hy ν) hν

theorem lower_estimate {x : J → ℝ} [NeZero n] [NeZero N]
    (H : Window W a b) (g : Mesh V a b ε) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hh : 0 ≤ h) (he : 0 < ε) (hc : 0 ≤ C)
    (hC : ∀ y ∈ Set.Icc 0 b, phi y ≤ C) (hx : x ∈ box J 0 M) (hcap : C * (T * k) ≤ ε*M)
    (hn : NoContact p n W V T (Fintype.card J * M) a b h ε N)
    (hm : response p W T (probes V x) μ = μ) :
    value p W T (probes V x) μ ≤ avgFree p n W T (probes V x) (netRate V) N h + penalty k ε * T +
      ε * mass (probes V x) := by
  by_contra! hpos
  have hp : 0 < excess p n W (netRate V) N h ε T (probes V x) μ := by
    rw [excess]
    linarith
  obtain ⟨t,x,ν,u⟩ := at_probe g H hh ht hx hm hp
  obtain ⟨ht',hx⟩ := u.interior g H hk hh he hc hC hcap
  have hlt := hn t _ (g.probes_marked H u.coord) (probes_le u.coord V) u.time ν
    (u.probe_slope g H hh hx)
  exact (not_lt.mpr (u.time_slope g H hh ht')) hlt

theorem avg_le_free (u : Valid L b) (p : Dist Q) (n N : ℕ) [NeZero n] [NeZero N]
    (H : Window W a b) (r : Valid K b) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hc : 0 ≤ C) (hC : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    avgFree p n W t L K N h ≤ free p n W t L / n + C * (h * (Fintype.card Q + mass K)) := by
  rw [avgFree,avgCost,div_le_iff₀ (cast_pos n),add_mul,div_mul_cancel₀ _ (cast_pos n).ne']
  refine grid_bound fun i hi => ?_
  have l := full_valid (n := n) u H.bound ht
  have he := l.cost_add_le ((exposure_valid r H.high hh N i).sites_valid n) (iid p n) hC
  rw [sites_mass,mul_left_comm C,mul_comm (n:ℝ)] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exposure_mass r hh i hi.le) hc) (cast_pos n).le))

end
end Selection.Optimizers
