module

public import OddSpin.HeatDerivative

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-!
# Moving integrands

The diagonal rule needs only existence of one partial derivative in
a neighbourhood, continuity of that partial at the base point, and
the other partial at the base point. This avoids differentiating a
Gaussian density of shrinking variance.
-/

lemma between_dist {x y z : ℝ} (h : z ∈ uIcc x y) : dist z x ≤ dist y x := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases mem_uIcc.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂)),sub_le_sub_iff_right]
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    linarith

lemma diagonal {t u : ℝ} {F G : ℝ → ℝ → ℝ}
    (h : ∀ᶠ r in 𝓝 t, ∀ s, HasDerivAt (fun a => F a s) (G r s) r)
    (hc : ContinuousAt (Function.uncurry G) (t,t))
    (hg : HasDerivAt (F t) u t) :
    HasDerivAt (fun a => F a a) (G t t + u) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have ht : Tendsto (fun a => slope (fun r => F r a) t a) (𝓝[≠] t) (𝓝 (G t t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
    obtain ⟨r,hr,hg'⟩ := Metric.eventually_nhds_iff.mp h
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds t (lt_min hδ hr))] with a ha h₁
    have he := lt_min_iff.mp (Metric.mem_ball.mp h₁)
    obtain ⟨z,hz,he'⟩ := slope_witness (fun x => F x a) (fun x => G x a)
      (show t ≠ a from Ne.symm ha) (fun w hw => hg' ((between_dist hw).trans_lt he.2) a)
    rw [← he']
    exact hd (x := (z,a)) (by rw [Prod.dist_eq]; exact max_lt ((between_dist hz).trans_lt he.1) he.1)
  refine (ht.add hg).congr' (Eventually.of_forall fun a => ?_)
  simp only [slope_def_field]; ring

variable {Y : Type*} [TopologicalSpace Y] {y : Y} {G F : Y → ℝ → ℝ}

structure Local (G : Y → ℝ → ℝ) (y : Y) : Prop where
  cont : ∀ z, ContinuousAt (Function.uncurry G) (y,z)
  slices : ∀ᶠ r in 𝓝 y, Continuous (G r)
  uniform : ∃ A, 0 ≤ A ∧ ∀ᶠ r in 𝓝 y, ∀ z, |G r z| ≤ maj A z

lemma Local.base (h : Local G y) : EG (G y) := by
  obtain ⟨A,hA,ha⟩ := h.uniform
  exact ⟨h.slices.self_of_nhds,A,hA,ha.self_of_nhds⟩

lemma Local.eventually_eg (h : Local G y) : ∀ᶠ s in 𝓝 y, EG (G s) := by
  obtain ⟨A,hA,ha⟩ := h.uniform
  exact (h.slices.and ha).mono fun _ ht => ⟨ht.1,A,hA,ht.2⟩

lemma Local.at_heat [FirstCountableTopology Y] (h : Local G y)
    {v x : Y → ℝ} (hv : ContinuousAt v y) (hx : ContinuousAt x y) :
    ContinuousAt (fun s => H (v s) (G s) (x s)) y := by
  refine expect_cont (G := fun s z => G s (x s+√(v s)*z)) ?_ ?_ ?_
  · exact h.eventually_eg.mono fun _ ht => (ht.affine _ _).cont
  · obtain ⟨A,hA,ha⟩ := h.uniform
    obtain ⟨M,_,hM⟩ := choose_bound hx hv.sqrt
    exact ⟨A*(1+M),(ha.and hM).mono fun s hs z =>
      (hs.1 _).trans (maj_affine hA hs.2.1 hs.2.2 z)⟩
  · intro z
    have he : ContinuousAt (fun t => (t,x t+√(v t)*z)) y :=
      continuousAt_id.prodMk_nhds (hx.add (hv.sqrt.mul (continuousAt_const (y := z))))
    exact (h.cont (x y+√(v y)*z)).comp (f := fun t => (t,x t+√(v t)*z)) he

lemma Local.pull {X : Type*} [TopologicalSpace X] {x : X} {φ : X → Y}
    (h : Local G (φ x)) (hp : ContinuousAt φ x) : Local (G ∘ φ) x := by
  obtain ⟨A,hA,ha⟩ := h.uniform
  refine ⟨fun z => ?_,hp.eventually h.slices,A,hA,hp.eventually ha⟩
  have he : ContinuousAt (fun p : X × ℝ => (φ p.1,p.2)) (x,z) :=
    (hp.comp (x := (x,z)) continuousAt_fst).prodMk_nhds continuousAt_snd
  exact (h.cont z).comp (f := fun p : X × ℝ => (φ p.1,p.2)) he

variable {t : ℝ} {f g : ℝ → ℝ → ℝ}

lemma param_deriv (hf : Local f t) (hg : Local g t)
    (hd : ∀ᶠ r in 𝓝 t, ∀ z, HasDerivAt (fun s => f s z) (g r z) r) (v x : ℝ) :
    HasDerivAt (fun s => H v (f s) x) (H v (g t) x) t := by
  obtain ⟨A,hA,ha⟩ := hg.uniform
  refine expect_deriv (F := fun s z => f s (x+√v*z)) (G := fun s z => g s (x+√v*z))
    (hf.base.affine _ _) (hg.base.affine _ _).cont
    ⟨A*(1+max |x| |√v|),ha.mono fun _ h z => (h _).trans
      (maj_affine hA (le_max_left _ _) (le_max_right _ _) z)⟩ ?_
  filter_upwards [hf.eventually_eg,hd] with s h h'
  exact ⟨(h.affine _ _).cont,fun z => h' _⟩

/-- Moving-time formula for the Gaussian transition. -/
theorem flow {u w : ℝ → ℝ} (ht : 0 < t)
    (hf : Local f t) (hg : Local g t)
    (hd : ∀ᶠ r in 𝓝 t, ∀ z, HasDerivAt (fun s => f s z) (g r z) r)
    (hu : EG u) (hw : EG w)
    (h₁ : ∀ x, HasDerivAt (f t) (u x) x) (h₂ : ∀ x, HasDerivAt u (w x) x) (x : ℝ) :
    HasDerivAt (fun r => H r (f r) x) (H t (g t) x + H t w x / 2) t := by
  have hi : ∀ᶠ r in 𝓝 t, ∀ v, HasDerivAt (fun s => H v (f s) x) (H v (g r) x) r := by
    obtain ⟨A,hA,ha⟩ := hg.uniform
    filter_upwards [hf.eventually_eg, hg.eventually_eg, eventually_eventually_nhds.mpr ha,
      eventually_eventually_nhds.mpr (hd.and hf.eventually_eg)] with r hfi hgi hai hdi
    intro v
    refine expect_deriv (F := fun s z => f s (x+√v*z)) (G := fun s z => g s (x+√v*z))
      (hfi.affine _ _) (hgi.affine _ _).cont
      ⟨A*(1+max |x| |√v|),hai.mono fun _ h z => (h _).trans
        (maj_affine hA (le_max_left _ _) (le_max_right _ _) z)⟩ ?_
    exact hdi.mono fun _ h => ⟨(h.2.affine _ _).cont,fun z => h.1 _⟩
  refine diagonal (F := fun s r => H r (f s) x) (G := fun s r => H r (g s) x) hi
    ?_ (variance hf.base hu hw h₁ h₂ ht x)
  · exact (hg.pull (x := (t,t)) continuousAt_fst).at_heat continuousAt_snd continuousAt_const


end
end OddSpin.Heat
