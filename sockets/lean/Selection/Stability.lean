module
public import Selection.Graph
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Closed graph compactness, without any continuity of optimizers. -/
theorem nearby {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] [CompactSpace X]
    {D : Set (Z × X)} (h : IsClosed D) {z : Z} (hz : ∀ x, (z,x) ∉ D) :
    ∀ᶠ u in 𝓝 z, ∀ x, (u,x) ∉ D := by
  have hc := isClosedMap_fst_of_compactSpace _ h
  have he : z ∉ Prod.fst '' D := by
    rintro ⟨⟨w,x⟩,hd,h'⟩
    change w = z at h'
    subst w
    exact hz x hd
  filter_upwards [hc.isOpen_compl.mem_nhds he] with u hu x hx
  exact hu ⟨(u,x),hx,rfl⟩

def clip01 (s : ℝ) := min (max s 0) 1

theorem clip01_ct : Continuous clip01 :=
  (continuous_id.max continuous_const).min continuous_const

theorem clip01_mem (s : ℝ) : clip01 s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem clip01_eq {s : ℝ} (h : s ∈ Set.Icc (0:ℝ) 1) : clip01 s = s := by
  rw [clip01,max_eq_left h.1,min_eq_left h.2]

@[simp] theorem clip01_zero : clip01 0 = 0 := clip01_eq ⟨le_rfl,zero_le_one⟩

theorem near01 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioc (0:ℝ) 1 := by
  exact eventually_mem_nhdsWithin.and ((ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

variable {c ε : ℝ}

theorem optimum_near {Z : Type} [TopologicalSpace Z] {G : Z → Rate Q}
    {U : Z → (Fin k → Q) → ℝ} {s : Z → ℝ} {z : Z} (hg : Varies G) (h : Continuous U)
    (ht : Continuous s) (l : ∀ x, Valid (G x) b) (w : ∀ x i, U x i ∈ Set.Icc 0 b)
    (t0 : ∀ x, 0 ≤ s x) (ho : Optimum p (U z) (s z) (G z) c) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 z, ∀ μ, response p (U x) (s x) (G x) μ = μ →
      value p (U x) (s x) (G x) μ < c + ε := by
  have g : Varies (fun x : Z × Trial Q => G x.1) :=
    Varies.comp @hg continuous_fst
  have hr := response_ct p (ht.comp continuous_fst) (h.comp continuous_fst)
    continuous_snd @g (fun x => l x.1) (fun x => w x.1) (fun x => t0 x.1)
  have hv := value_ct p (ht.comp continuous_fst) (h.comp continuous_fst)
    continuous_snd @g (fun x => l x.1) (fun x => w x.1) (fun x => t0 x.1)
  have hclosed := (isClosed_eq hr continuous_snd).inter
    (isClosed_le (continuous_const (y := c+ε)) hv)
  have hn := nearby hclosed (z := z) fun μ hμ =>
    (not_lt.mpr hμ.2) ((ho.le hμ.1).trans_lt (lt_add_of_pos_right _ he))
  filter_upwards [hn] with x hx μ hμ
  exact lt_of_not_ge fun h' => hx μ ⟨hμ,h'⟩

@[simp] theorem blur_zero {X : Type} (u : X → ℝ) : blur 0 u = u := by
  ext i
  simp [blur,soft]

theorem blur_path_ct {X : Type} (u : X → ℝ) :
    Continuous fun s => blur (clip01 s) u :=
  continuous_pi fun _ => ((continuous_const.sub clip01_ct).mul continuous_const).add clip01_ct

theorem blur_upper (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (ho : Optimum p W t 0 c) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ μ, response p (blur s W) t 0 μ = μ →
      value p (blur s W) t 0 μ < c + ε := by
  have hv : Varies (fun _ : ℝ => (0 : Rate Q)) := zero_reg.fixed
  have hx := optimum_near @hv (blur_path_ct W) (continuous_const (y := t))
    (fun _ => Valid.zero hb) (fun x => blur_mem hb h (clip01_mem x)) (fun _ => ht)
    (z := 0) (p := p) (c := c) (by simpa using ho) he
  filter_upwards [near01,hx.filter_mono nhdsWithin_le_nhds] with s hs h'
  rwa [clip01_eq ⟨hs.1.le,hs.2⟩] at h'

theorem blur_lower (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (ho : Optimum p W t 0 c) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ c', Optimum p (blur s W) t 0 c' → c - ε < c' := by
  obtain ⟨μ,hm,hc,_⟩ := ho
  have hv : Varies (fun _ : ℝ => (0 : Rate Q)) := zero_reg.fixed
  have hct := value_ct p (continuous_const (y := t)) (blur_path_ct W)
    (continuous_const (y := μ)) @hv (fun _ => Valid.zero hb)
    (fun x => blur_mem hb h (clip01_mem x)) (fun _ => ht)
  have hh : c - ε < value p (blur (clip01 0) W) t 0 μ := by
    rw [clip01_zero,blur_zero,hc]
    linarith
  have h' := (hct.tendsto 0).eventually (lt_mem_nhds hh)
  filter_upwards [near01,h'.filter_mono nhdsWithin_le_nhds] with s hs hv' c' ho
  have h01 : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  obtain ⟨ν,hν,hj⟩ := blur_trial hb h ht h01 hm
  rw [clip01_eq h01] at hv'
  exact lt_of_lt_of_le hv' (hj.trans (ho.le hν))

end
end Selection

