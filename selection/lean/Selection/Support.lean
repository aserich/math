module
public import Selection.Maximum

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

variable {L K : Rate Q} {s : ℝ} {v : Q → ℝ}

theorem backward_trial (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (hs : 0 ≤ s) (hst : s ≤ t) (hm : response p W t L μ = μ) :
    Below (response p W (t-s) L μ) μ ∧
    value p W t L μ ≤ value p W (t-s) L μ + s * energy W μ := by
  have m := l.plus (messages_valid l.ge h (sub_nonneg.mpr hst) μ)
  have k' := messages_valid l.ge h hs μ
  have he : L + messages (t-s) W μ + messages s W μ = L + messages t W μ := by
    rw [add_assoc,← messages_add,sub_add_cancel]
  have ho := m.below_add k' p
  have hg := (m.cost_add_bounds k' p).2
  unfold response at hm
  rw [he,hm] at ho
  rw [he,hm,av_self_gain] at hg
  refine ⟨ho,?_⟩
  unfold value
  linarith

theorem backward_support (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (hs : 0 ≤ s) (hst : s ≤ t) (hm : response p W t L μ = μ) :
    ∃ ν, response p W (t-s) L ν = ν ∧
      value p W t L μ ≤ value p W (t-s) L ν + s * energy W μ := by
  obtain ⟨ho,hg⟩ := backward_trial l h hs hst hm
  obtain ⟨ν,he,hj⟩ := comparable_fixed l h (sub_nonneg.mpr hst) (Or.inr ho)
  exact ⟨ν,he,by linarith⟩

theorem forward_trial (l : Valid L b) (w : Valid K b)
    (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) (hm : response p W t L μ = μ) :
    Below μ (response p W t (L+K) μ) ∧
    value p W t L μ + av μ (gain K) ≤ value p W t (L+K) μ := by
  have m := l.plus (messages_valid l.ge h ht μ)
  have ho := m.below_add w p
  have hg := (m.cost_add_bounds w p).1
  unfold response at hm
  rw [hm,add_right_comm L] at ho
  rw [hm,add_right_comm L] at hg
  refine ⟨ho,?_⟩
  unfold value
  linarith

theorem forward_support (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hv : v ∈ box Q 0 b) (hm : response p W t L μ = μ) :
    ∃ ν, response p W t (L + s • point v) ν = ν ∧
      value p W t L μ + s * probe μ v ≤ value p W t (L + s • point v) ν := by
  have w := (Valid.point l.ge hv).scale hs
  obtain ⟨ho,hg⟩ := forward_trial l w h ht hm
  obtain ⟨ν,he,hj⟩ := comparable_fixed (l.plus w) h ht (Or.inl ho)
  change value p W t L μ + av μ (fun q => s * ridge v q) ≤ _ at hg
  rw [av_left] at hg
  exact ⟨ν,he,hg.trans hj⟩

theorem response_blur (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) (p : Dist Q) (μ : Trial Q) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Below (response p (blur s W) t 0 μ) (response p W t 0 μ) := by
  rw [response,response,zero_add,zero_add,messages_blur]
  exact (messages_valid hb h ht μ).blur_order hs p

omit [Fintype Q] in
theorem blur_mem (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (z : Fin k → Q) : blur s W z ∈ Set.Icc 0 b :=
  ⟨hs.1.trans (soft_mem hb hs (h z)).1,(soft_mem hb hs (h z)).2⟩

theorem blur_trial (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hm : response p W t 0 μ = μ) :
    ∃ ν, response p (blur s W) t 0 ν = ν ∧
      value p (blur s W) t 0 μ ≤ value p (blur s W) t 0 ν := by
  have ho := response_blur hb h ht p μ hs
  rw [hm] at ho
  exact comparable_fixed (Valid.zero hb) (blur_mem hb h hs) ht (Or.inr ho)

end
end Selection

