module
public import Sockets.Witness

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t s : ℝ} {μ ν : Fin k → Trial Q}
  {D E : Fin k → Rate Q} {p : Dist Q} {i j : Fin k} {Z : Type} [TopologicalSpace Z]

variable {S : Type} [Fintype S] {M : Model S Q k} {x y : Exposure Q k}

variable {ε c C : ℝ} {Ψ Φ : Fin k → (Fin k → Trial Q) → Dist Q → ℝ}

def insertion (M : Model S Q k) (t : ℝ) (μ : Fin k → Trial Q) :=
  F M (sent M (stage Q k t) μ) + (1 - k*t) * H M.factor μ

theorem insertion_eq (M : Model S Q k) (t : ℝ) (μ : Fin k → Trial Q) :
    insertion M t μ = J M (stage Q k t) μ + (1-t)*H M.factor μ := by
  unfold insertion J
  simp only [stage]
  ring

theorem close_capacity (h : Sound M b) (ho : Maximum M (stage Q k 1) c) (he : 0 < ε) :
    ∃ Ψ : Tests Q k, Balanced Ψ ∧ ∃ η ∈ Set.Ioc (0:ℝ) 1,
      ∀ t ∈ Set.Icc (1-η) 1, ∀ μ,
        insertion M t μ ≤ c+ε+penaltySum Ψ μ (B M (stage Q k t) μ) := by
  have hv := stage_allowed Q k h.ge (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  obtain ⟨Ψ,hΨ,hc⟩ := penalty_witness (h.B_ct hv) (h.J_ct hv) (fun _ hm => ho.le hm)
    (show 0 < ε/2 by positivity)
  let A := ℝ × (Fin k → Trial Q)
  let T (a : A) := min (max a.1 0) 1
  let G (a : A) := stage Q k (T a)
  have ht : Continuous T := (continuous_fst.max continuous_const).min continuous_const
  have hg : Changes G := varies_stage ht
  have ha (a) : Allowed (G a) b := stage_allowed Q k h.ge
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  have hu := hΨ.vary continuous_snd (h.B_vary hg ha continuous_snd)
  have hw := (h.J_vary hg continuous_snd).add
    ((continuous_const (y := 1) |>.sub ht).mul ((H_ct h.fac.toRegular).comp continuous_snd))
  have hr := nearby (isClosed_le (continuous_const (y := c+ε) |>.add hu) hw)
    (z := 1) (fun μ hμ => by
      change c+ε+penaltySum Ψ μ (B M (G (1,μ)) μ) ≤
        J M (G (1,μ)) μ + (1-T (1,μ))*H M.factor μ at hμ
      simp only [G,T,max_eq_left zero_le_one,min_self,sub_self,zero_mul,add_zero] at hμ
      linarith [hc μ])
  obtain ⟨r,hr0,hr⟩ := Metric.mem_nhds_iff.mp hr
  let η := min (r/2) 1
  have hη : η ≤ 1 := min_le_right _ _
  refine ⟨Ψ,hΨ,η,⟨lt_min (by positivity) zero_lt_one,hη⟩,?_⟩
  intro t ht μ
  have ht0 : 0 ≤ t := (sub_nonneg.mpr hη).trans ht.1
  have Ht : t ∈ Metric.ball (1:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1,show η ≤ r/2 from min_le_left _ _]
  have hx := hr Ht μ
  change ¬ (c+ε+penaltySum Ψ μ (B M (G (t,μ)) μ) ≤
    J M (G (t,μ)) μ + (1-T (t,μ))*H M.factor μ) at hx
  simp only [G,T,max_eq_left ht0,min_eq_left ht.2] at hx
  rw [insertion_eq]
  exact le_of_not_ge hx

def inspectAt (M : Model S Q k) (Ψ : Tests Q k) (j : Fin k) (μ : Fin k → Trial Q)
    (q : Dist S) := (M.routing j).E fun i => Ψ i μ (q.image (M.port j))

theorem Balanced.inspect_ct (h : Balanced Ψ) (M : Model S Q k) (j : Fin k) :
    Continuous (Function.uncurry (inspectAt M Ψ j)) :=
  Dist.continuous_E continuous_const (fun i => (h.ct i).comp
    (continuous_fst.prodMk ((Dist.image_ct (M.port j)).comp continuous_snd)))

theorem inspect_sum (h : Sound M b) (r : Balanced Ψ) (μ : Fin k → Trial Q)
    (ν : Fin k → Trial S) :
    (∑ j, av (ν j) (inspectAt M Ψ j μ)) =
      penaltySum Ψ μ (transposeLaws M.routing (slotPrior M) (report M.prior M.port ν)) := by
  have he (j) : av (ν j) (inspectAt M Ψ j μ) =
      (M.routing j).E fun i => av (ν j) (fun q => Ψ i μ (q.image (M.port j))) :=
    (av_reg (ν j)).average (M.routing j) fun i => (r.atLaw i μ).comp (Dist.image_ct _)
  simp only [he,penaltySum,transposeLaws]
  refine (route_sum h.sym (fun j i => av (ν j) (fun q => Ψ i μ (q.image (M.port j))))).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [lawSum_av _ _ _ (r.atLaw i μ)]
  exact (M.routing i).eq fun j => (project_av _ _ _ (r.atLaw i μ)).symm
end
end Sockets

