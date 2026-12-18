module
public import Selection.Secant

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

theorem right_short {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioc (0:ℝ) a :=
  eventually_mem_nhdsWithin.and ((ge_mem_nhds ha).filter_mono nhdsWithin_le_nhds)

theorem at_zero_le {f : ℝ → ℝ} (h : Continuous f) {c : ℝ}
    (hh : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≤ c) : f 0 ≤ c :=
  le_of_tendsto (h.continuousWithinAt.tendsto) hh

theorem le_at_zero {f : ℝ → ℝ} (h : Continuous f) {c : ℝ}
    (hh : ∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ f s) : c ≤ f 0 :=
  ge_of_tendsto (h.continuousWithinAt.tendsto) hh

variable [NeZero n] [NeZero N]

theorem backward_slope (H : Window W a b) (l : Valid L b) (r : Valid K b)
    (hh : 0 ≤ h) (ht : 0 < t) (hm : response p W t L μ = μ)
    (hmax : ∀ s ∈ Set.Ioc (0:ℝ) t, ∀ ν, response p W (t-s) L ν = ν →
      value p W (t-s) L ν - avgFree p n W (t-s) L K N h - C * (t-s) ≤
      value p W t L μ - avgFree p n W t L K N h - C * t) :
    av (smoothed p n W t L K N h) (gain (graphUnit W)) + C ≤ energy W μ := by
  let u := fun s : ℝ => max (t-s) 0
  have hc : Continuous u := (continuous_const.sub continuous_id').max continuous_const
  have v : Varies fun _ : ℝ => L := l.fixed
  have hj := smoothed_ct p n N H @v (fun _ => l) hc (fun _ => le_max_right _ _) r hh
  have hx : Continuous fun s : ℝ =>
      av (smoothed p n W (u s) L K N h) (gain (graphUnit W)) + C :=
    ((av_ct (graphUnit_valid H.one H.bound).gain_ct).comp hj).add continuous_const
  have he : u 0 = t := by simp [u,ht.le]
  rw [← he]
  apply at_zero_le hx
  filter_upwards [right_short ht] with s hs
  obtain ⟨ν,hν,hb⟩ := backward_support l H.bound hs.1.le hs.2 hm
  have h1 := hmax s hs ν hν
  have h2 := time_secant p H l r hh hs.1.le hs.2 N n
  rw [show u s = t-s from max_eq_left (sub_nonneg.mpr hs.2)]
  apply le_of_mul_le_mul_left _ hs.1
  linarith

theorem forward_slope (H : Window W a b) (l : Valid L b) (r : Valid K b)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hm : response p W t L μ = μ)
    (hv : v ∈ box Q 0 b) (hD : 0 < D)
    (hmax : ∀ s ∈ Set.Ioc (0:ℝ) D, ∀ ν, response p W t (L+s • point v) ν = ν →
      value p W t (L+s • point v) ν - avgFree p n W t (L+s • point v) K N h - ε*s ≤
      value p W t L μ - avgFree p n W t L K N h) :
    probe μ v ≤ probe (pooled p (smoothed p n W t L K N h)) v + ε := by
  let G := fun s : ℝ => L + max s 0 • point v
  have g : Varies G := by
    intro A _ a f ha hf
    exact (l.fixed ha hf).add (((ha.max continuous_const).mul ((point_reg v).fixed ha hf)))
  have l' : ∀ s, Valid (G s) b :=
    fun s => l.plus ((Valid.point H.one hv).scale (le_max_right _ _))
  have hj := smoothed_ct p n N H @g l' continuous_const (fun _ => ht) r hh
  have hx : Continuous fun s : ℝ =>
      probe (pooled p (smoothed p n W t (G s) K N h)) v + ε :=
    ((av_ct (ridge_p v)).comp ((pooled_ct p).comp hj)).add continuous_const
  have he : G 0 = L := by simp [G]
  rw [← he]
  apply le_at_zero hx
  filter_upwards [right_short hD] with s hs
  obtain ⟨ν,hν,hb⟩ := forward_support l H.bound ht hs.1.le hv hm
  have h1 := hmax s hs ν hν
  have h2 := site_secant p H l r hh ht hv hs.1.le N n
  rw [show G s = L+s • point v by rw [show G s = L+max s 0 • point v from rfl,max_eq_left hs.1.le]]
  apply le_of_mul_le_mul_left _ hs.1
  linarith

end
end Selection

