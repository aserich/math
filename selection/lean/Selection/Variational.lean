module
public import Selection.Checks

/-! Convexity, upper semicontinuity and the entropy identity away from
a stationary law. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection
variable {Q : Type} [Fintype Q] {n k : ℕ} {a b s t : ℝ} {μ : Trial Q} {p : Dist Q}
  {W : Config Q k → ℝ} {L K : Rate Q}

theorem Valid.ray_support (l : Valid L b) (r : Valid K b)
    (p : Dist Q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s-t)*av (update p (L + t • K)) (gain K) ≤
      cost p (L + s • K) - cost p (L + t • K) := by
  have he (u) : gain (u • K) = fun q => (u:ℝ) * gain K q := rfl
  rcases _root_.le_total t s with h|h
  · have hh := ((l.plus (r.scale ht)).cost_add_bounds (r.scale (sub_nonneg.mpr h)) p).1
    rwa [he,av_left,add_assoc,← add_smul,add_sub_cancel] at hh
  have hh := ((l.plus (r.scale hs)).cost_add_bounds (r.scale (sub_nonneg.mpr h)) p).2
  rw [he,av_left,add_assoc,← add_smul,add_sub_cancel] at hh
  linarith

theorem Valid.ray_convex (l : Valid L b) (r : Valid K b) (p : Dist Q) :
    ConvexOn ℝ (Set.Ici (0:ℝ)) (fun s => cost p (L+s • K)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv he
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  let z := u*x+v*y
  let c := av (update p (L+z • K)) (gain K)
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 := mul_le_mul_of_nonneg_left (l.ray_support r p hx hz) hu
  have h2 := mul_le_mul_of_nonneg_left (l.ray_support r p hy hz) hv
  change cost p (L+z • K) ≤ u * cost p (L+x • K) + v * cost p (L+y • K)
  have hc : u * ((x-z)*c) + v*((y-z)*c) = 0 := by
    calc
      _ = ((u*x+v*y)-(u+v)*z)*c := by ring
      _ = 0 := by rw [he,one_mul]; simp [z]
  unfold c at hc
  linarith only [h1,h2,hc,congrArg (fun w => w * cost p (L+z • K)) he]

theorem finite_time_convex (p : Dist Q) (n : ℕ) [NeZero n] (l : Valid L b)
    (hw : ∀ z, W z ∈ Set.Icc 0 b) :
    ConvexOn ℝ (Set.Ici (0:ℝ)) (fun t => free p n W t L / n) := by
  have he (t : ℝ) : full n W t L = sites n L + t • graphRate W 1 := by
    rw [full,add_comm,graph_eq,graph_eq,mul_one,smul_smul,mul_comm t]
  unfold free
  simp only [he]
  have h := (l.sites_valid n).ray_convex
    (graph_valid l.ge hw zero_le_one) (iid p n)
  simpa only [smul_eq_mul,div_eq_inv_mul] using h.smul (inv_nonneg.mpr (cast_pos n).le)

theorem finite_exposure_convex (p : Dist Q) (n : ℕ) [NeZero n] (l : Valid L b) (r : Valid K b)
    (hw : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ici (0:ℝ)) (fun s => free p n W t (L+s • K) / n) := by
  unfold free
  simp only [full_plus,sites_scale]
  have h := (full_valid (n:=n) l hw ht).ray_convex (r.sites_valid n) (iid p n)
  simpa only [smul_eq_mul,div_eq_inv_mul] using h.smul (inv_nonneg.mpr (cast_pos n).le)

/-- Upper semicontinuity along jointly varying time, interaction and
exposure. Compactness is applied only to the extremizing laws. -/
theorem optimum_usc {Z : Type} [TopologicalSpace Z] {G : Z → Rate Q}
    {U : Z → Config Q k → ℝ} {s C : Z → ℝ} (hg : Varies G) (h : Continuous U)
    (ht : Continuous s) (l : ∀ x, Valid (G x) b) (w : ∀ x i, U x i ∈ Set.Icc 0 b)
    (t0 : ∀ x, 0 ≤ s x) (ho : ∀ x, Optimum p (U x) (s x) (G x) (C x)) :
    UpperSemicontinuous C := by
  intro z y hy
  change C z < y at hy
  filter_upwards [optimum_near @hg h ht l w t0 (ho z) (sub_pos.mpr hy)] with x hx
  obtain ⟨ν,hf,he,_⟩ := ho x
  have hu := hx ν hf
  rwa [he,add_sub_cancel] at hu

theorem trial_entropy (h : 0 ≤ W) (ht : 0 ≤ t) (hm : Bary p μ) :
    av (response p W t 0 μ) entropy - t * batch (av μ) k (dependence W) =
      entropy p - t * truth p W + value p W t 0 μ := by
  obtain ⟨b,hb,hw⟩ := finite_cap W h
  have hh := (messages_valid hb hw ht μ).cloud_entropy p
  have hd := tensor_dependence (μ := fun _ => μ) (u := fun _ => p) (fun _ => hm) h
  simp only [tensor_same] at hd
  let G := fun x j => batch (av μ) k fun q => phi (slice W q j x)
  have hc : known p (messages t W μ) = t * ∑ j : Fin k, p.E (fun x => G x j) := by
    change p.E (fun x => t * ∑ j, G x j) = _
    rw [p.left,p.sum univ G]
  change batch (av μ) k (dependence W) = truth p W + ((k:ℝ)-1) * energy W μ -
    ∑ j, p.E (fun x => G x j) at hd
  rw [response,zero_add,hh,hc,hd,value,zero_add]
  ring

