module

public import OddSpin.Stability

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Moment
noncomputable section
open OneStep

/-!
# Exact one-step structure from stability

The moment projection and its response are used separately. There is
no commutation assumption. The scalar estimates have fixed constants
before a is taken to zero. In particular the constants do not depend
on the distance to the projected trial or on mesh depth.
-/

variable {H : Space} {x : ℝ → Box H} {p : ℕ} {m₀ v c q C D : ℝ}
  {m δ : ℝ → ℝ} {F : ℝ → Branches H} {R : ℝ → Box H → Box H}
  {f : ℝ → Box H → Replica.Tr → ℝ} {g : ℝ → Box H → Replica.Qu → ℝ}

def err (p : ℕ) (C a δ : ℝ) := C * (a^2 + ((p:ℝ)-1)*δ)
def path (p : ℕ) (x z : Box H) := segment (x^(p-1)) (z^(p-1))

lemma err_nn (hp : 3 ≤ p) (hC : 0 ≤ C) (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ err p C a d := by
  have : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact mul_nonneg hC (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hd))

theorem err_lim (hd : Tendsto δ (𝓝[>] 0) (𝓝 0)) (p : ℕ) (C : ℝ) :
    Tendsto (fun a => err p C a (δ a)) (𝓝[>] 0) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [err] using ((ha.pow 2).add (hd.const_mul ((p:ℝ)-1))).const_mul C

lemma eventually_interval :
    ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1) : ∀ᶠ a in 𝓝 (0:ℝ), a < 1).filter_mono
      nhdsWithin_le_nhds] with a ha ha'
  exact ⟨ha,ha'⟩

/-- Local hypotheses on the old trial and the line from the projected
input. The linear response concerns the entire weighted space. Only the
comparison for two and four paths is used to bound its leading term. -/
structure Chord (p : ℕ) (c a m q v δ C D : ℝ) (F : Branches H)
    (R : Box H → Box H) (f : Box H → Replica.Tr → ℝ) (g : Box H → Replica.Qu → ℝ)
    (x : Box H) : Prop where
  old : Cube x
  near : Near x m q δ
  fix : Same (R (x^(p-1))) x
  oldResp : Cube (R (x^(p-1)))
  newResp : Cube (R ((proj F m x)^(p-1)))
  preserve : OneLevel F m (R ((proj F m x)^(p-1)))
  gaussian : ∀ t ∈ Icc (0:ℝ) 1,
    Near (path p x (proj F m x) t) m (q^(p-1)) (((p:ℝ)-1)*δ) →
    Tests m (gaussianMoment m v 1) (gaussianMoment m v 2) (err p C a δ)
      (f (path p x (proj F m x) t)) (g (path p x (proj F m x) t))
  hessian : ResponseAlong a c (D*a) R ((proj F m x)^(p-1)) (x^(p-1))
    (x-proj F m x) (f ∘ path p x (proj F m x)) (g ∘ path p x (proj F m x))

theorem project_eventually (hp : 3 ≤ p) (hc : 0 ≤ c) (hq : q ∈ Icc (0:ℝ) 1)
    (hm : m₀ ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (h : Stable p c q m₀ v)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀)) (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hδ : ∀ᶠ a in 𝓝[>] 0, 0 ≤ δ a)
    (htest : ∀ᶠ a in 𝓝[>] 0,
      Chord p c a (m a) q v (δ a) C D (F a) (R a) (f a) (g a) (x a)) :
    ∀ᶠ a in 𝓝[>] 0, Same (x a) (proj (F a) (m a) (x a)) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun a : ℝ => D*a) (𝓝[>] 0) (𝓝 0) := by simpa using ha.const_mul D
  filter_upwards [h.eventual hm hv ht hd (err_lim hd p C) hl, htest, hδ,
    ht.eventually (isOpen_Ioo.mem_nhds hm),eventually_interval] with a hs h₁ h₂ hm' ha'
  refine exact_projection (F a) ha' hp hc hq hm' (gaussianMoment_abs hm'.2.le hv _)
    (gaussianMoment_abs hm'.2.le hv _) (qt_nonneg hm'.2.le hv) h₂
    (err_nn hp hC a h₂) (mul_nonneg hD ha'.1.le) h₁.old h₁.near h₁.oldResp h₁.newResp
    h₁.fix h₁.preserve ?_ h₁.hessian hs
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
    with t h₃
  have h₄ := Ioc_subset_Icc_self h₃
  exact h₁.gaussian t h₄ (segment_near hp hq h₁.old (proj_cube _ _ h₁.old)
    h₁.near (near_proj _ hm' h₁.old h₂ h₁.near) h₄)

end
end OddSpin.Moment
