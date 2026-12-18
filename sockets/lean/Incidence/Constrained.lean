module
public import Sockets.Upper

@[expose] public section
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sockets
variable {Q S : Type} [Fintype Q] [Fintype S] {k : ℕ} {a b d t ε c : ℝ} {μ ν : Fin k → Trial Q}
  {M : Model S Q k} {U : (Fin k → Trial Q) → Fin k → Trial Q} {Z : Set (Fin k → Trial Q)}


/-- The subcover need only cover the closed support of the empirical laws. -/
theorem witness_on {V : (Fin k → Trial Q) → ℝ} (hz : IsClosed Z)
    (hu : Continuous U) (hv : Continuous V)
    (hm : ∀ μ ∈ Z, U μ = μ → V μ ≤ c) (he : 0 < ε) :
    ∃ Ψ : Tests Q k, Balanced Ψ ∧ ∀ μ ∈ Z, V μ ≤ c + ε + penaltySum Ψ μ (U μ) := by
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  let G (μ : Z) := V μ - (c+ε)
  let P (F : Z → ℝ) := ∃ Ψ : Tests Q k, Balanced Ψ ∧
    F = fun μ : Z => penaltySum Ψ μ (U μ)
  have hz' : P (fun _ => 0) := by
    refine ⟨0,zero_balanced,funext fun μ => ?_⟩
    change 0 = ∑ i, av (U μ i) (fun _ => 0)
    simp [av_const]
  have ha (f g) (hf : P f) (hg : P g) : P (fun x => f x + g x) := by
    obtain ⟨Ψ,hΨ,rfl⟩ := hf
    obtain ⟨Φ,hΦ,rfl⟩ := hg
    exact ⟨_,hΨ.plus hΦ,funext fun μ => (penalty_add hΨ hΦ μ _).symm⟩
  suffices hh : ∃ f, P f ∧ ∀ μ, G μ ≤ f μ by
    obtain ⟨f,⟨Ψ,hΨ,rfl⟩,h⟩ := hh
    exact ⟨Ψ,hΨ,fun μ hμ => sub_le_iff_le_add'.mp (h ⟨μ,hμ⟩)⟩
  have hc : Continuous G := (hv.comp continuous_subtype_val).sub continuous_const
  refine compact_majorant hc P hz' ha fun μ hμ => ?_
  have hne : ∃ i, μ.val i ≠ U μ i := by
    by_contra! hh
    unfold G at hμ
    linarith [hm μ μ.property (funext hh).symm]
  obtain ⟨i,hi⟩ := hne
  obtain ⟨g,hg,hp⟩ := separate_av hi
  have hd : 0 < (av (μ.val i) g - av (U μ i) g)^2 := by rw [← sq_abs];positivity
  let m := (G μ+1) / (av (μ.val i) g - av (U μ i) g)^2
  have hm' : 0 < m := div_pos (by linarith) hd
  have hw := charge_balanced hu hg m i
  refine ⟨_,hw.vary continuous_subtype_val (hu.comp continuous_subtype_val),
    fun x => ?_,⟨_,hw,rfl⟩,?_⟩
  · simp only [Function.comp_apply,charge_eq U hg,mul_assoc,← sq]
    exact mul_nonneg hm'.le (sq_nonneg _)
  simp only [Function.comp_apply,charge_eq U hg,mul_assoc,← sq]
  rw [show m * (av (μ.val i) g - av (U μ i) g)^2 = G μ + 1 from div_mul_cancel₀ _ hd.ne']
  exact lt_add_one _

theorem close_on (h : Sound M b) (hz : IsClosed Z)
    (ho : ∀ μ ∈ Z, B M (stage Q k 1) μ = μ → J M (stage Q k 1) μ ≤ c) (he : 0 < ε) :
    ∃ Ψ : Tests Q k, Balanced Ψ ∧ ∃ η ∈ Set.Ioc (0:ℝ) 1,
      ∀ t ∈ Set.Icc (1-η) 1, ∀ μ ∈ Z,
        insertion M t μ ≤ c+ε+penaltySum Ψ μ (B M (stage Q k t) μ) := by
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  have hv := stage_allowed Q k h.ge (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  obtain ⟨Ψ,hΨ,hc⟩ := witness_on hz (h.B_ct hv) (h.J_ct hv) ho
    (show 0 < ε/2 by positivity)
  let A := ℝ × Z
  let T (a : A) := min (max a.1 0) 1
  let G (a : A) := stage Q k (T a)
  have ht : Continuous T := (continuous_fst.max continuous_const).min continuous_const
  have hg : Changes G := varies_stage ht
  have ha (a) : Allowed (G a) b := stage_allowed Q k h.ge
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  have hs : Continuous (fun z : A => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hu := hΨ.vary hs (h.B_vary hg ha hs)
  have hw := (h.J_vary hg hs).add
    ((continuous_const (y := 1) |>.sub ht).mul ((H_ct h.fac.toRegular).comp hs))
  have hr := nearby (isClosed_le (continuous_const (y := c+ε) |>.add hu) hw)
    (z := 1) (fun μ hμ => by
      change c+ε+penaltySum Ψ μ (B M (G (1,μ)) μ) ≤
        J M (G (1,μ)) μ + (1-T (1,μ))*H M.factor μ at hμ
      simp only [G,T,max_eq_left zero_le_one,min_self,sub_self,zero_mul,add_zero] at hμ
      linarith [hc μ μ.property])
  obtain ⟨r,hr0,hr⟩ := Metric.mem_nhds_iff.mp hr
  let η := min (r/2) 1
  have hη : η ≤ 1 := min_le_right _ _
  refine ⟨Ψ,hΨ,η,⟨lt_min (by positivity) zero_lt_one,hη⟩,?_⟩
  intro t ht μ hμ
  have ht0 : 0 ≤ t := (sub_nonneg.mpr hη).trans ht.1
  have Ht : t ∈ Metric.ball (1:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1,show η ≤ r/2 from min_le_left _ _]
  have hx := hr Ht ⟨μ,hμ⟩
  change ¬ (c+ε+penaltySum Ψ μ (B M (G (t,⟨μ,hμ⟩)) μ) ≤
    J M (G (t,⟨μ,hμ⟩)) μ + (1-T (t,⟨μ,hμ⟩))*H M.factor μ) at hx
  simp only [G,T,max_eq_left ht0,min_eq_left ht.2] at hx
  rw [insertion_eq]
  exact le_of_not_ge hx
end Sockets
