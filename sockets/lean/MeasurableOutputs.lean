import Approximation
open Selection Sockets Finset Filter Topology
noncomputable section
namespace Codes.Compare
variable {S Q : Type} [Fintype S] [Fintype Q] {k : ℕ} {a b ε : ℝ}
    {M : Model S Q k} {U : Rate S} {W : Rate (Config Q k)}
    {K : Rate (Config Q k)} 

variable {Y : Type} [DecidableEq Y] {tag : Fin k → Y}
variable [Nonempty Q] [Nonempty S]

theorem measurable_limit (l : Approximable M.localObs b) (r : Approximable M.factor b)
    (ht : M.routing = routes tag) :
    ∃ c, Maximum M (stage Q k 1) c ∧
      Tendsto (density M tag) atTop (𝓝 c) ∧
      Tendsto (residual M tag) atTop (𝓝 (entropy M.prior - expense M + c)) := by
  have hs : Sound M b := ⟨l.1,r.1,ht.symm ▸ routes_sym tag⟩
  obtain ⟨c,hc⟩ := hs.maximum (stage_allowed Q k l.1.ge ⟨zero_le_one,le_rfl⟩)
  refine ⟨c,hc,?_⟩
  suffices h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, |density M tag n - c| < δ ∧
      |residual M tag n - (entropy M.prior - expense M + c)| < δ by
    exact ⟨Metric.tendsto_nhds.mpr fun δ hδ => (h δ hδ).mono fun n hn =>
      by rw [Real.dist_eq];exact hn.1,Metric.tendsto_nhds.mpr fun δ hδ =>
        (h δ hδ).mono fun n hn => by rw [Real.dist_eq];exact hn.2⟩
  intro δ hδ
  let C := (8:ℝ) + k + |(k:ℝ)-1|
  let e := δ / C
  have hC : 0 < C := by unfold C; positivity
  have he : 0 < e := div_pos hδ hC
  have hE : loss k e + 7*e = δ := by
    rw [show loss k e + 7*e = C*e by unfold loss C;ring]
    exact mul_div_cancel₀ _ hC.ne'
  obtain ⟨U,hu,uo,hg⟩ := l.2 e he
  obtain ⟨W,hw,wo,hf⟩ := r.2 e he
  let N := Sockets.modify M U W
  have lr : Ready N tag (max b (Fintype.card S : ℝ)) :=
    ⟨hu.wider (le_max_left _ _),hw.wider (le_max_left _ _),le_max_right _ _,ht⟩
  obtain ⟨d,hd⟩ := lr.sound.maximum (stage_allowed Q k lr.ge ⟨zero_le_one,le_rfl⟩)
  have h1 := abs_le.mp (opt_close hs hu.toChan hw.toChan hg hf uo wo hd hc)
  have h2 := abs_le.mp (cost_close hg hf)
  filter_upwards [Metric.tendsto_nhds.mp (lr.limit hd) e he,
    Metric.tendsto_nhds.mp (finite_residual lr hd) e he, eventually_gt_atTop 0] with n hn hm hp
  rw [Real.dist_eq,abs_lt] at hn hm
  have h3 := abs_le.mp (density_change hg hf hs hu.toChan hw.toChan (by positivity) tag n)
  have h4 := abs_le.mp (residual_close hs hu.toChan hw.toChan hg hf tag hp)
  unfold N at *
  rw [show (Sockets.modify M U W).prior = M.prior from rfl] at hm
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith only [hn,h3,h1,hE,he],by linarith only [hn,h3,h1,hE,he]⟩,
    ⟨by linarith only [hm,h4,h1,h2,hE],by linarith only [hm,h4,h1,h2,hE]⟩⟩

theorem arbitrary {A R : Type} [MeasurableSpace A] [MeasurableSpace R]
    (p : Selection.Dist S) (L : S → MeasureTheory.Measure A)
    (v : Fin k → S → Q) (K : Config Q k → MeasureTheory.Measure R)
    [∀ x, MeasureTheory.IsProbabilityMeasure (L x)]
    [∀ x, MeasureTheory.IsProbabilityMeasure (K x)] (tag : Fin k → Y) :
    let N : Model S Q k := ⟨p,Channel.full L,v,Channel.full K,routes tag⟩
    ∃ c, Maximum N (stage Q k 1) c ∧ Tendsto (density N tag) atTop (𝓝 c) ∧
      Tendsto (residual N tag) atTop (𝓝 (entropy p - expense N + c)) := by
  let N : Model S Q k := ⟨p,Channel.full L,v,Channel.full K,routes tag⟩
  exact measurable_limit (M:=N) (widen (output L) (le_max_left _ _))
    (widen (output K) (le_max_right _ _)) rfl
end Codes.Compare
