module
public import Selection.Center

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

variable {Ψ Φ : Statistic Q} {c ε h s z T : ℝ} {B : Trial Q → Trial Q}

def side (Q : Type) [Fintype Q] (z : ℝ) : Rate Q := z • pins Q

theorem side_valid (Q : Type) [Fintype Q] (hb : 2 ≤ b) (hz : 0 ≤ z) :
    Valid (side Q z) b :=
  ((pins_marked Q ⟨le_rfl,zero_le_one⟩ hb).scale hz).toValid

theorem side_mass (Q : Type) [Fintype Q] (z : ℝ) :
    mass (side Q z) = z * Fintype.card Q := by rw [side,mass_smul,pins_mass]

@[simp] theorem side_zero (Q : Type) [Fintype Q] : side Q 0 = 0 := zero_smul _ _

def SupportsUpper (p : Dist Q) (W : Config Q k → ℝ) (s z : ℝ) (Ψ : Statistic Q) (d : ℝ) :=
  ∀ μ, value p W s (side Q z) μ ≤ d + evalStat (response p W s (side Q z)) Ψ μ

theorem center_near (H : Window W a b) (ht : 0 ≤ T) (hΨ : Centered Ψ)
    (h : ∀ μ, value p W T 0 μ ≤ c + evalStat (response p W T 0) Ψ μ) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 (T,(0:ℝ)), SupportsUpper p W (max u.1 0) (max u.2 0) Ψ (c+ε) := by
  let Z := (ℝ × ℝ) × Trial Q
  let t := fun z : Z => max z.1.1 0
  let G := fun z : Z => side Q (max z.1.2 0)
  have hc : Continuous t := (continuous_fst.comp continuous_fst).max continuous_const
  have v : Varies G := by
    intro A _ a f ha hf
    have r := (pins_marked Q ⟨le_rfl,zero_le_one⟩ H.high).toValid
    exact (((continuous_snd.comp continuous_fst).comp ha).max continuous_const).mul
      (r.fixed ha hf)
  have l : ∀ z, Valid (G z) b := fun _ => side_valid Q H.high (le_max_right _ _)
  have h0 : ∀ z, 0 ≤ t z := fun _ => le_max_right _ _
  have hr := response_ct p hc continuous_const continuous_snd @v l (fun _ => H.bound) h0
  have hv := value_ct p hc continuous_const continuous_snd @v l (fun _ => H.bound) h0
  have hg := av_vary (f := fun z => atLaw Ψ z.2) hr
    (hΨ.ct.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hk := isClosed_le (continuous_const (y := c+ε) |>.add hg) hv
  have hy := nearby hk (z := (T,0)) (fun μ hμ => by
    change c + ε + av (response p W (max T 0) (side Q (max 0 0)) μ) (atLaw Ψ μ) ≤
      value p W (max T 0) (side Q (max 0 0)) μ at hμ
    rw [max_eq_left ht,max_self,side_zero] at hμ
    have hm := h μ
    unfold evalStat at hm
    linarith)
  filter_upwards [hy] with u hu μ
  exact le_of_not_ge (hu μ)

theorem Optimum.support_interval (H : Window W a b) (ht : 0 ≤ T) (ho : Optimum p W T 0 c)
    (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∃ h ∈ Set.Ioc (0:ℝ) 1,
      ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (0:ℝ) h,
        SupportsUpper p W (earlier k T n) z Ψ (c+ε) := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨Ψ,hΨ,hc⟩ := ho.center H ht hh
  have hx := center_near H ht hΨ hc hh
  rw [nhds_prod_eq,show c + ε/2 + ε/2 = c+ε by ring] at hx
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp hx
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨Ψ,hΨ,min (r/2) 1,⟨lt_min (by positivity) zero_lt_one,min_le_right _ _⟩,?_⟩
  filter_upwards [(earlier_limit k T).eventually hA] with n hn z hz
  have hz' : B z := hr' (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
    exact (hz.2.trans (min_le_left _ _)).trans_lt (by linarith))
  have hu := h hn hz'
  simpa only [max_eq_left (earlier_mem k n ht).1,max_eq_left hz.1] using hu

end
end Selection

