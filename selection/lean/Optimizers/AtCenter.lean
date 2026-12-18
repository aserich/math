module
public import Optimizers.OneProbe

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable {c : ℝ}

theorem upper_center (r : Valid L b) (H : Window W a b) (ht : 0 ≤ T) (ho : Optimum p W T L c)
    (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∀ μ, value p W T L μ ≤
      c + ε + evalStat (response p W T L) Ψ μ := by
  have v : Varies fun _ : Trial Q => L := r.fixed
  have hc : Continuous (response p W T L) :=
    response_ct p continuous_const continuous_const continuous_id @v
      (fun _ => r) (fun _ => H.bound) (fun _ => ht)
  have hj : Continuous (value p W T L) :=
    value_ct p continuous_const continuous_const continuous_id @v
      (fun _ => r) (fun _ => H.bound) (fun _ => ht)
  exact center_bound hc hj (fun _ hm => ho.le hm) he

def UpperAt (L : Rate Q) (p : Dist Q) (W : Config Q k → ℝ) (s z : ℝ) (Ψ : Statistic Q) (d : ℝ) :=
  ∀ μ, value p W s (L + side Q z) μ ≤ d + evalStat (response p W s (L + side Q z)) Ψ μ

theorem near_L (l₀ : Valid L b) (H : Window W a b) (ht : 0 ≤ T) (hΨ : Centered Ψ)
    (h : ∀ μ, value p W T L μ ≤ c + evalStat (response p W T L) Ψ μ) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 (T,(0:ℝ)), UpperAt L p W (max u.1 0) (max u.2 0) Ψ (c+ε) := by
  let Z := (ℝ × ℝ) × Trial Q
  let t := fun z : Z => max z.1.1 0
  let G := fun z : Z => L + side Q (max z.1.2 0)
  have hc : Continuous t := (continuous_fst.comp continuous_fst).max continuous_const
  have v : Varies G := by
    intro A _ a f ha hf
    have r := (pins_marked Q ⟨le_rfl,zero_le_one⟩ H.high).toValid
    exact (l₀.fixed ha hf).add ((((continuous_snd.comp continuous_fst).comp ha).max continuous_const).mul
      (r.fixed ha hf))
  have l : ∀ z, Valid (G z) b := fun _ => l₀.plus (side_valid Q H.high (le_max_right _ _))
  have h0 : ∀ z, 0 ≤ t z := fun _ => le_max_right _ _
  have hr := response_ct p hc continuous_const continuous_snd @v l (fun _ => H.bound) h0
  have hv := value_ct p hc continuous_const continuous_snd @v l (fun _ => H.bound) h0
  have hg := av_vary (f := fun z => atLaw Ψ z.2) hr
    (hΨ.ct.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hk := isClosed_le (continuous_const (y := c+ε) |>.add hg) hv
  have hy := nearby hk (z := (T,0)) (fun μ hμ => by
    change c + ε + av (response p W (max T 0) (L + side Q (max 0 0)) μ) (atLaw Ψ μ) ≤
      value p W (max T 0) (L + side Q (max 0 0)) μ at hμ
    rw [max_eq_left ht,max_self,side_zero,add_zero] at hμ
    have hm := h μ
    unfold evalStat at hm
    linarith)
  filter_upwards [hy] with u hu μ
  exact le_of_not_ge (hu μ)

theorem upper_interval (l₀ : Valid L b) (H : Window W a b) (ht : 0 ≤ T) (ho : Optimum p W T L c)
    (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∃ h ∈ Set.Ioc (0:ℝ) 1,
      ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (0:ℝ) h,
        UpperAt L p W (earlier k T n) z Ψ (c+ε) := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨Ψ,hΨ,hc⟩ := upper_center l₀ H ht ho hh
  have hx := near_L l₀ H ht hΨ hc hh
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
end Selection.Optimizers
