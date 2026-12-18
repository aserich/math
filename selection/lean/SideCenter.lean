import Selection.Nonnegative
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sparse.Side


variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Selection.Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Selection.Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : ℝ}
variable {w : Copies Q n → ℝ}
variable {ε z r d opt : ℝ} {Ψ : Statistic Q} {N : ℕ}

variable {X : Rate Q} {J : Type} [Fintype J] {V : J → Q → ℝ} {μ ν : Trial Q}
theorem central (bx : Valid X b) (H : Window W a b) (ht : 0 ≤ T) (ho : Optimum p W T X c)
    (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∀ μ, value p W T X μ ≤
      c + ε + evalStat (response p W T X) Ψ μ := by
  have r := bx
  have v : Varies fun _ : Trial Q => X := r.fixed
  have hc : Continuous (response p W T X) :=
    response_ct p continuous_const continuous_const continuous_id @v
      (fun _ => r) (fun _ => H.bound) (fun _ => ht)
  have hj : Continuous (value p W T X) :=
    value_ct p continuous_const continuous_const continuous_id @v
      (fun _ => r) (fun _ => H.bound) (fun _ => ht)
  exact center_bound hc hj (fun _ hm => ho.le hm) he

def Major (X : Rate Q) (p : Selection.Dist Q) (W : Config Q k → ℝ) (s z : ℝ) (Ψ : Statistic Q) (d : ℝ) :=
  ∀ μ, value p W s (X + side Q z) μ ≤ d + evalStat (response p W s (X + side Q z)) Ψ μ

theorem major_near (bx : Valid X b) (H : Window W a b) (ht : 0 ≤ T) (hΨ : Centered Ψ)
    (h : ∀ μ, value p W T X μ ≤ c + evalStat (response p W T X) Ψ μ) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 (T,(0:ℝ)), Major X p W (max u.1 0) (max u.2 0) Ψ (c+ε) := by
  let Z := (ℝ × ℝ) × Trial Q
  let t := fun z : Z => max z.1.1 0
  let G := fun z : Z => X + side Q (max z.1.2 0)
  have hc : Continuous t := (continuous_fst.comp continuous_fst).max continuous_const
  have v : Varies G := by
    intro A _ a f ha hf
    have r := (pins_marked Q ⟨le_rfl,zero_le_one⟩ H.high).toValid
    apply (bx.fixed ha hf).add
    exact (((continuous_snd.comp continuous_fst).comp ha).max continuous_const).mul
      (r.fixed ha hf)
  have l : ∀ z, Valid (G z) b := fun _ => bx.plus (side_valid Q H.high (le_max_right _ _))
  have h0 : ∀ z, 0 ≤ t z := fun _ => le_max_right _ _
  have hr := response_ct p hc continuous_const continuous_snd @v l (fun _ => H.bound) h0
  have hv := value_ct p hc continuous_const continuous_snd @v l (fun _ => H.bound) h0
  have hg := av_vary (f := fun z => atLaw Ψ z.2) hr
    (hΨ.ct.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hk := isClosed_le (continuous_const (y := c+ε) |>.add hg) hv
  have hy := nearby hk (z := (T,0)) (fun μ hμ => by
    change c + ε + av (response p W (max T 0) (X + side Q (max 0 0)) μ) (atLaw Ψ μ) ≤
      value p W (max T 0) (X + side Q (max 0 0)) μ at hμ
    rw [max_eq_left ht,max_self,side_zero,add_zero] at hμ
    have hm := h μ
    unfold evalStat at hm
    linarith)
  filter_upwards [hy] with u hu μ
  exact le_of_not_ge (hu μ)

theorem major_interval (bx : Valid X b) (H : Window W a b) (ht : 0 ≤ T) (ho : Optimum p W T X c)
    (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∃ h ∈ Set.Ioc (0:ℝ) 1,
      ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (0:ℝ) h,
        Major X p W (earlier k T n) z Ψ (c+ε) := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨Ψ,hΨ,hc⟩ := central bx H ht ho hh
  have hx := major_near bx H ht hΨ hc hh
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
def budget (X : Rate Q) (k : ℕ) (T : ℝ) :=
  mass X + Fintype.card Q + T * k + 1

theorem budget_bound (X : Rate Q) [NeZero n] (W : Config Q k → ℝ) (ht : 0 ≤ T)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : repeats k T n ≤ 1) :
    mass (X + side Q z) + earlier k T n * k + mass (restRate n W T) ≤ budget X k T := by
  rw [budget,mass_add,side_mass,rest_mass]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hz.2))
    (mul_le_mul_of_nonneg_right (earlier_mem _ _ ht).2 (by positivity))) hr

def control (X : Rate Q) [NeZero n] (p : Selection.Dist Q) (W : Config Q k → ℝ)
    (T z b opt C : ℝ) (Ψ : Statistic Q) :=
  ∀ q : Selection.Dist (Config Q n),
    addCost p (addition n W T (X + side Q z)) q ≤
      opt + addTest p (addition n W T (X + side Q z)) Ψ q +
      correction k T n * energy W (empirical q) +
      C * (1/((n:ℝ)+1) + bridgeRoot W b (budget X k T) T (repeats k T n) q)

theorem local_control [NeZero n] (bx : Valid X b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : repeats k T n ≤ 1)
    (he : 0 < ε) (hΨ : Continuous Ψ) (hu : Major X p W (earlier k T n) z Ψ (opt + ε))
    (hf : ∀ {q : Selection.Dist (Config Q n)} {P : Rate (Copies Q n)} {b B D : ℝ},
      Bridge P q b B D → ∀ p : Selection.Dist Q,
      av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) +
      ε + C * (1/((n:ℝ)+1) + √D)) :
    control X (n := n) p W T z b (opt+3*ε) (C + costCoeff b (budget X k T) ε) Ψ := by
  intro q
  have hs := earlier_mem k n ht
  have l := bx.plus (side_valid Q H.high hz.1)
  have u := H.rest_valid hk ht n
  have h := H.bridge hs l u q (budget_bound X W ht hz hr)
  have hc := h.cost_le p he
  have htest := hf h p
  rw [paired_actual,paired_predicted_cost H hs.1 l u,rest_mass] at hc
  rw [paired_actual,paired_predicted_test H hs.1 l u _ _ (atLaw_ct hΨ _),rest_mass] at htest
  have hx := hu (empirical q)
  have hh := H.energy_correction hk ht q
  have hnn := mul_nonneg (costCoeff_nn b (budget X k T) he.le)
    (show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity)
  unfold value evalStat at hx
  unfold predicted at hc
  unfold addCost addTest addition bridgeRoot
  linarith

theorem control_interval (bx : Valid X b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T X opt) (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∃ h ∈ Set.Ioc (0:ℝ) 1,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ [NeZero n], ∀ z ∈ Set.Icc (0:ℝ) h,
        control X (n := n) p W T z b (opt+3*ε) C Ψ := by
  obtain ⟨Ψ,hΨ,h,hh,hu⟩ := major_interval bx H ht ho he
  obtain ⟨C,hC,hf⟩ := test_transport hΨ.ct he
  refine ⟨Ψ,hΨ,h,hh,C+costCoeff b (budget X k T) ε,add_nonneg hC
    (costCoeff_nn _ _ he.le),?_⟩
  filter_upwards [hu,(repeats_limit hk T).eventually (ge_mem_nhds zero_lt_one)]
    with n hn hr _ z hz
  exact local_control bx H hk ht ⟨hz.1,hz.2.trans hh.2⟩ hr he hΨ.ct (hn z hz) (hf n)
end Sparse.Side
