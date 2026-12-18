module
public import Selection.Ascent

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

variable {L K : Rate Q}

theorem finite_cap (W : (Fin k → Q) → ℝ) (hw : ∀ i, 0 ≤ W i) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ i, W i ∈ Set.Icc 0 b :=
  ⟨1 + ∑ i, W i, le_add_of_nonneg_right (sum_nonneg fun i _ => hw i), fun i =>
    ⟨hw i,(single_le_sum (f := W) (fun j _ => hw j) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)⟩⟩

theorem phi_cap (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0:ℝ) b, phi x ≤ C := by
  obtain ⟨M,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) b) phi_ct.continuousOn
  exact ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((h x hx).trans (le_max_left _ _)))⟩

theorem response_bary (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) (p : Dist Q) (μ : Trial Q) : Bary p (response p W t L μ) :=
  (l.plus (messages_valid l.ge h ht μ)).update_bary p

theorem fixed_iff (h : ∀ z, W z ∈ Set.Icc 0 b) (hb : 1 ≤ b) (ht : 0 ≤ t) :
    Fixed p W t μ ↔ response p W t 0 μ = μ := by
  have r := messages_valid hb h ht μ
  rw [response,zero_add]
  constructor
  · intro hm
    exact av_ext fun f hf => (r.update_test p hf).trans (hm.2 f hf).symm
  intro he
  refine ⟨he ▸ r.update_bary p,fun f hf => ?_⟩
  exact (congrArg (fun ρ => av ρ f) he).symm.trans (r.update_test p hf)

theorem response_fixed (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Dist Q) : ∃ μ, response p W t L μ = μ := by
  obtain ⟨μ,he,_⟩ := comparable_fixed l h ht
    (Or.inl (response_bary l h ht p (pureLaw p)).bottom)
  exact ⟨μ,he⟩

def Optimum (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) (c : ℝ) :=
  ∃ μ, response p W t L μ = μ ∧ value p W t L μ = c ∧
    ∀ ν, response p W t L ν = ν → value p W t L ν ≤ c

theorem optimum_exists (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Dist Q) : ∃ c, Optimum p W t L c := by
  have v : Varies fun _ : Trial Q => L := l.fixed
  have hc : Continuous (response p W t L) :=
    response_ct p continuous_const continuous_const continuous_id @v
      (fun _ => l) (fun _ => h) (fun _ => ht)
  have hj : Continuous (value p W t L) :=
    value_ct p continuous_const continuous_const continuous_id @v
      (fun _ => l) (fun _ => h) (fun _ => ht)
  obtain ⟨μ,he,hm⟩ := (isClosed_eq hc continuous_id).isCompact.exists_isMaxOn
    (response_fixed l h ht p) hj.continuousOn
  exact ⟨_,μ,he,rfl,fun _ hn => hm hn⟩

theorem Optimum.le {c : ℝ} (ho : Optimum p W t L c) (h : response p W t L μ = μ) :
    value p W t L μ ≤ c := by
  obtain ⟨_,_,_,hh⟩ := ho
  exact hh _ h

theorem Optimum.comparable {c : ℝ} (ho : Optimum p W t L c)
    (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (hm : Below μ (response p W t L μ) ∨ Below (response p W t L μ) μ) :
    value p W t L μ ≤ c := by
  obtain ⟨_,he,hv⟩ := comparable_fixed l h ht hm
  exact hv.trans (ho.le he)

theorem Optimum.selection {c : ℝ} (ho : Optimum p W t 0 c)
    (h : ∀ z, W z ∈ Set.Icc 0 b) (hb : 1 ≤ b) (ht : 0 ≤ t)
    (hl : Tendsto (density p W t) atTop (𝓝 c)) : SelectionLimit p W t := by
  obtain ⟨μ,he,hv,hm⟩ := ho
  rw [value_zero] at hv
  refine ⟨μ,(fixed_iff h hb ht).mpr he,fun ν hn => ?_,by rwa [hv]⟩
  rw [hv,← value_zero]
  exact hm ν ((fixed_iff h hb ht).mp hn)

theorem value_upper (hk : 1 ≤ k) (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) (p : Dist Q) (μ : Trial Q)
    {C : ℝ} (hC : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    value p W t L μ ≤ cost p L + C * (t * k) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc := l.cost_add_le (messages_valid l.ge h ht μ) p hC
  rw [messages_mass] at hc
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') ht)
    (energy_nn h μ))).trans hc

end
end Selection

