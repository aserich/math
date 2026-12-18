import SideUpper
import SideBorel
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sparse.Side
variable {Q : Type} [Fintype Q] {n k : ℕ} {a b s t c ε : ℝ} {p : Selection.Dist Q}
    {W : (Fin k → Q) → ℝ} {X : Rate Q}

theorem positive (hx : Marked X a b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (ho : Optimum p W t X c) :
    Tendsto (fun n : ℕ => free p n W t X / n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [upper hx.toValid H hk ht ho he,lower hx H hk p ht he] with n hu hl
  obtain ⟨μ,hm,hc,_⟩ := ho
  have hh := hl μ hm
  rw [hc] at hh
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

omit [Fintype Q] in
theorem path (hx : Valid X b) : Varies (fun s : ℝ => push X (blur (clip01 s))) := by
  intro A _ a f ha hf
  apply hx.vary (f:=fun i v => f i (blur (clip01 (a i)) v))
  have hmap : Continuous (fun z : A × (Q → ℝ) => blur (clip01 (a z.1)) z.2) := by
    refine continuous_pi fun i => ?_
    have ht : Continuous (fun z : A × (Q → ℝ) => clip01 (a z.1)) := clip01_ct.comp (ha.comp continuous_fst)
    exact ((continuous_const.sub ht).mul ((continuous_apply i).comp continuous_snd)).add ht
  exact hf.comp (continuous_fst.prodMk hmap)

omit [Fintype Q] in
theorem at_zero (X : Rate Q) : push X (blur (clip01 0)) = X := by
  ext f
  simp [push]

theorem near (hx : Valid X b) (hw : ∀ i, W i ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (ho : Optimum p W t X c) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z, Optimum p (blur s W) t (push X (blur s)) z → |z-c| < ε := by
  have hu := optimum_near (path hx) (blur_path_ct W) (continuous_const (y := t))
    (fun s => hx.blur (clip01_mem s)) (fun s => blur_mem hx.ge hw (clip01_mem s)) (fun _ => ht)
    (z := 0) (p := p) (c := c) (by rwa [at_zero,clip01_zero,blur_zero]) he
  obtain ⟨μ,hm,hc,_⟩ := ho
  have hv := value_ct p (continuous_const (y:=t)) (blur_path_ct W)
    (continuous_const (y:=μ)) (path hx) (fun s => hx.blur (clip01_mem s))
    (fun s => blur_mem hx.ge hw (clip01_mem s)) (fun _ => ht)
  have hh : c - ε < value p (blur (clip01 0) W) t (push X (blur (clip01 0))) μ := by
    rw [at_zero,clip01_zero,blur_zero,hc]
    linarith
  have hl := (hv.tendsto 0).eventually (lt_mem_nhds hh)
  filter_upwards [near01,hu.filter_mono nhdsWithin_le_nhds,hl.filter_mono nhdsWithin_le_nhds]
    with s hs h1 h2 z hz
  have hi : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  rw [clip01_eq hi] at h1 h2
  have hb : Below (response p (blur s W) t (push X (blur s)) μ) μ := by
    have H := (hx.plus (messages_valid hx.ge hw ht μ)).blur_order hi p
    refine Below.trans (ν:=response p W t X μ) ?_ (by rw [hm];exact Below.refl μ)
    rw [response,response,messages_blur]
    exact H
  obtain ⟨ν,hν,hj⟩ := comparable_fixed (hx.blur hi) (blur_mem hx.ge hw hi) ht (Or.inr hb)
  have hd := hj.trans (hz.le hν)
  obtain ⟨y,hy,rfl,_⟩ := hz
  exact abs_lt.mpr ⟨by linarith,by linarith [h1 y hy]⟩

theorem finite_close (hx : Valid X b) (hw : ∀ i, W i ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x ∈ Set.Icc 0 b, |phi (soft s x) - phi x| ≤ ε) (hn : 0 < n) :
    |free p n (blur s W) t (push X (blur s)) / n - free p n W t X / n| ≤ ε * (t + mass X) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp := cast_pos n
  have hc := (full_valid (n:=n) hx hw ht).blur_cost hs (iid p n) he
  have hh : push (full n W t X) (blur s) = full n (blur s W) t (push X (blur s)) := by
    ext f
    simp only [full,graph_blur,push,Pi.add_apply,sites_apply]
    rfl
  rw [full_mass,hh] at hc
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hc.trans_eq (by ring)

theorem exposure (hx : Valid X b) (hw : ∀ i, W i ∈ Set.Icc 0 b)
    (hk : 1 ≤ k) (p : Selection.Dist Q) (ht : 0 ≤ t) :
    ∃ c, Optimum p W t X c ∧
      Tendsto (fun n : ℕ => free p n W t X / n) atTop (𝓝 c) := by
  obtain ⟨c,ho⟩ := optimum_exists hx hw ht p
  let B := max b 2
  have hh : 2 ≤ B := le_max_right _ _
  have hx' : Valid X B := ⟨hx.toRegular,hx.ge.trans (le_max_left _ _),
    Supports.mono hx.supp (T:=box Q 0 B) fun {_} h i => ⟨(h i).1,(h i).2.trans (le_max_left _ _)⟩⟩
  have hw' : ∀ i, W i ∈ Set.Icc 0 B := fun i =>
    ⟨(hw i).1,(hw i).2.trans (le_max_left _ _)⟩
  refine ⟨c,ho,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have he' : 0 < ε/3 := by positivity
  have hn := hx.mass_nn
  have hp : 0 < t + mass X + 1 := by positivity
  have hd := soft_uniform B (div_pos he' hp)
  obtain ⟨s,hs,hc,hm⟩ := (near01.and ((near hx' hw' ht ho he').and
    (hd.filter_mono nhdsWithin_le_nhds))).exists
  have hi : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have l : Marked (push X (blur s)) s B := ⟨hx'.blur hi,hi.1,
    Supports.push_map hx'.supp (blur_ct s) (fun _ hw i => soft_mem hx'.ge hi (hw i))⟩
  have H : Window (blur s W) s B := ⟨hs.1,hs.2,hh,fun i => soft_mem hx'.ge hi (hw' i)⟩
  obtain ⟨d,hD⟩ := optimum_exists l.toValid H.bound ht p
  have hlim := positive l H hk ht hD
  filter_upwards [Metric.tendsto_nhds.mp hlim _ he',eventually_gt_atTop 0] with n hl hpos
  rw [Real.dist_eq] at hl ⊢
  have hg := (finite_close (p:=p) hx' hw' ht hi hm hpos).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      (div_pos he' hp).le).trans_eq (div_mul_cancel₀ _ hp.ne'))
  rcases abs_lt.mp (hc d hD) with ⟨h1,h2⟩
  rcases abs_lt.mp hl with ⟨h3,h4⟩
  rcases abs_le.mp hg with ⟨h5,h6⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
/-- A finite Borel base intensity on the entire likelihood box. The first
    equality specifies the rate on all continuous tests, including its mass. -/
theorem borel (hb : 1 < b) (ξ : Measure (box Q 0 b)) [IsFiniteMeasure ξ]
    (hw : ∀ i, W i ∈ Set.Icc 0 b) (hk : 1 ≤ k) (p : Selection.Dist Q) (ht : 0 ≤ t) :
    ∃ (L : Rate Q) (c : ℝ), Valid L b ∧
        (∀ f, Continuous f → L f = ∫ v, f v.val ∂ξ) ∧ Optimum p W t L c ∧
        Tendsto (fun n : ℕ => free p n W t L / n) atTop (𝓝 c) := by
  obtain ⟨L,hL,hξ⟩ := represent hb.le ξ
  obtain ⟨c,ho,hl⟩ := exposure hL hw hk p ht
  exact ⟨L,c,hL,hξ,ho,hl⟩
end Sparse.Side
