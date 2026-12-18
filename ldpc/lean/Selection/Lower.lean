module
public import Selection.Contact

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

theorem scale_small (c : ℝ) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r*c < δ := by
  have hp : 0 < |c|+1 := by positivity
  refine ⟨δ / (|c|+1),div_pos hd hp,?_⟩
  have hl := mul_lt_mul_of_pos_left ((le_abs_self c).trans_lt (lt_add_one _)) (div_pos hd hp)
  rwa [div_mul_cancel₀ _ hp.ne'] at hl

theorem finite_lower [NeZero n] [NeZero N]
    (H : Window W a b) (g : Mesh V a b ε) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hh : 0 ≤ h) (he : 0 < ε) (hc : 0 ≤ C)
    (hC : ∀ y ∈ Set.Icc 0 b, phi y ≤ C) (hM : 0 ≤ M) (hcap : C * (T * k) ≤ ε*M)
    (hn : NoContact p n W V T (Fintype.card J * M) a b h ε N)
    (hm : response p W T 0 μ = μ) :
    value p W T 0 μ ≤ avgFree p n W T 0 (netRate V) N h + penalty k ε * T := by
  by_contra! hpos
  have hp : 0 < excess p n W (netRate V) N h ε T 0 μ := by
    rw [excess,mass_zero,mul_zero,sub_zero]
    linarith
  obtain ⟨t,x,ν,u⟩ := contact_exists g H hh ht hM hm hp
  obtain ⟨ht',hx⟩ := u.interior g H hk hh he hc hC hcap
  have hlt := hn t _ (g.probes_marked H u.coord) (probes_le u.coord V) u.time ν
    (u.probe_slope g H hh hx)
  exact (not_lt.mpr (u.time_slope g H hh ht')) hlt

/-- The lower estimate is simultaneous over all solutions at the target. -/
theorem Window.lower (H : Window W a b) (hk : 1 ≤ k)
    (p : Dist Q) (ht : 0 ≤ T) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ μ, response p W T 0 μ = μ →
      value p W T 0 μ < density p W T n + δ := by
  obtain ⟨C,hc,hC⟩ := phi_cap b
  have hd' : 0 < δ/2 := by positivity
  obtain ⟨e,he,hsmall⟩ := scale_small ((6*(k:ℝ)+2)*T) hd'
  obtain ⟨m,V,g⟩ := exists_mesh Q b H.pos he
  let M := C * (T*k) / e
  have hM : 0 ≤ M := by unfold M; positivity
  have hm : C * (T * k) ≤ e*M := (mul_div_cancel₀ _ he.ne').ge
  obtain ⟨h,hh,hl⟩ := scale_small (C * (Fintype.card Q + mass (netRate V))) hd'
  obtain ⟨r,hr,hu⟩ := g.no_contact H p T (Fintype.card (Fin m) * M) hh he
  let : NeZero r := ⟨hr⟩
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hn' μ hμ
  let : NeZero n := ⟨hn'.ne'⟩
  have h1 := finite_lower H g hk ht hh.le he hc.le hC hM hm hn hμ
  have h2 := avg_le_density p n (r*n) H (g.marked H.pos.le H.one).toValid ht hh.le hc.le hC
  unfold penalty at h1
  linarith

end
end Selection

