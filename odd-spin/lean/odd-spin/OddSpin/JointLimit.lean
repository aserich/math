module
public import OddSpin.JointWalk
public import OddSpin.JumpRealization
public import OddSpin.ResponseLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Identification of the Gaussian response on all finite meshes
For a fixed grid first pass to the limit along intensities n.
Only after this identification do we use the uniform comparison,
whose constants are independent of the number of cuts. -/
open Heat Set Real OneStep Moment
variable {ms ns : List ℝ} {a c δ : ℝ} {i : ℕ} {T : Shape} {x : Box forest}

open Classical in
def early (c : ℝ) (y : Mark ms) (i : ℕ) (T : Shape) (n : ℕ) :=
  if h : Low c (amp c n) n then Tree.raw (reply c h.1 y) (degree i) T else 0

lemma Rises.weak_limit (s : Rises (0::ms)) (ho : ordered ms)
    (y : Mark ms) (he : ∀ t ∈ Ico (0:ℝ) 1, pair (vec y) t = s.up t)
    (hc : 0<c) (ht : Good (degree i) T) :
    Tendsto (early c y i T) atTop (𝓝 (s.spin c (degree i) T)) := by
  let k := degree i
  have hk : 0<k := by unfold k degree; omega
  let G := fun n => moment (posterior (ms:=ms) (s.chain (amp c n) n 0 0)) sign k T
  let C := responseCost k (0::ms).length
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (s.walk_limit hc ht)
  have he' : Tendsto (fun n => dist (early c y i T n) (G n)) atTop (𝓝 0) := by
    have hl := ((amp_limit c).const_mul ((2:ℝ)^k*128*√c)).add
      (((amp_limit c).pow 2).const_mul (C*c))
    rw [zero_pow (by decide : 2≠0),mul_zero,mul_zero,zero_add] at hl
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hl
    filter_upwards [amp_low hc] with n hn
    rw [Real.dist_eq,early,dite_eq_left hn,raw_return _ _ _ _ ht.1]
    have hdn := dePoisson_post ho hn.1 y (hn.eq hc.le) hk ht
    have hd := process_swap (fun u => moment (posterior u) sign k T) _ _
      (s.one_response ho y he hk ht hn.1) n
    rw [s.chain_copies,abs_sub_comm] at hd
    refine (abs_sub_le _ (moment (posterior (copiesOf hn.1 y n)) sign k T) _).trans
      ((add_le_add hdn hd).trans_eq ?_)
    change 2^k*128*amp c n^2*√n+n*(C*amp c n^4) =
      2^k*128*√c*amp c n+C*c*amp c n^2
    rw [show (2:ℝ)^k*128*amp c n^2*√n = 2^k*128*(amp c n^2*√n) by ring,hn.fluctuations,
      show (n:ℝ)*(C*amp c n^4) = C*(n*amp c n^2)*amp c n^2 by ring,hn.2]
    ring
  have hr := he'.add h₁
  rw [zero_add] at hr
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_triangle _ _ _) hr)

theorem Rises.near (s : Rises (0::ms)) (ho : ordered ms) (hs : s.total≤1)
    (hc : 0<c) (ha : Tiny a) (hx : x ∈ domain) (hδ : 0 ≤ δ)
    (h : ∀ᵐ t ∂Replica.unit, |pair x t-s.up t| ≤ δ) (i : ℕ) :
    ∀ᵐ T ∂Tree.law (degree i),
      |Tree.raw (R c a x) (degree i) T - s.spin c (degree i) T| ≤ allowance c a 0 δ i := by
  obtain ⟨y,hy⟩ := s.variance_mark ho hs
  let z : Record := ⟨ms,ho,y⟩
  have he : closeAt x z.box 0 δ := by
    change ∀ᵐ t ∂Replica.unit, |pair x t - pair (vec y) t| ≤ δ
    filter_upwards [h,inside_unit] with t ht hu
    rwa [hy _ hu]
  have h₁ (n : ℕ) : ∀ᵐ T ∂Tree.law (degree i), Low c (amp c n) n →
      |Tree.raw (R c a x) (degree i) T - early c y i T n| ≤ allowance c a (amp c n) δ i := by
    by_cases hn : Low c (amp c n) n
    · have h₂ := closed_uniform hc.le ha hn.1 hx z.mem hδ he i
      have h₃ := ae_of_ae_map (view_law i).measurable.aemeasurable
        (p:=fun t => |R c a x i t-R c (amp c n) z.box i t| ≤ _)
        (by rw [(view_law i).map_eq]; exact h₂)
      filter_upwards [h₃,same_raw (record_out hc.le hn.1 z) i] with T ht he
      intro _
      rw [early,dite_eq_left hn,← show Tree.raw (R c (amp c n) z.box) (degree i) T =
        Tree.raw (reply c hn.1 y) (degree i) T from he]
      simpa only [raw_at] using ht
    exact Eventually.of_forall fun _ hh => False.elim (hn hh)
  have ht := (show Continuous (fun t => allowance c a t δ i) by
    unfold allowance; fun_prop).tendsto 0
  filter_upwards [ae_all_iff.mpr h₁,good_ae (degree i)] with T hT hv
  apply le_of_tendsto_of_tendsto ((s.weak_limit ho y hy hc hv).const_sub _).abs (ht.comp (amp_limit c))
  exact (amp_low hc).mono fun n hn => hT n hn



lemma Rises.near_mark (s : Rises (0::ms)) (ho : ordered ms) (hs : s.total≤1)
    (hc : 0<c) (ha : Tiny a) (hn : ordered ns) (y : Mark ns) (hδ : 0 ≤ δ)
    (h : ∀ᵐ t ∂Replica.unit, |pair (vec y) t-s.up t| ≤ δ) (i : ℕ) :
    ∀ᵐ T ∂Tree.law (degree i),
      |Tree.raw (reply c ha y) (degree i) T - s.spin c (degree i) T| ≤ allowance c a 0 δ i := by
  let z : Record := ⟨ns,hn,y⟩
  filter_upwards [s.near ho hs hc ha z.mem hδ h i,
    same_raw (record_out hc.le ha z) i] with T ht he
  rw [←show Tree.raw (R c a z.box) (degree i) T =
    Tree.raw (reply c ha y) (degree i) T from he]
  exact ht

theorem Rises.heat_comparison (s : Rises (0::ms)) (z : Rises (0::ns))
    (ho : ordered ms) (hs : s.total≤1) (hn : ordered ns) (hz : z.total≤1)
    (hc : 0<c) (hδ : 0≤δ) (h : ∀ᵐ t ∂Replica.unit, |s.up t-z.up t| ≤ δ) (i : ℕ) :
    ∀ᵐ T ∂Tree.law (degree i),
      |s.spin c (degree i) T - z.spin c (degree i) T| ≤ allowance c 0 0 δ i := by
  obtain ⟨y,hy⟩ := s.variance_mark ho hs
  have he : ∀ᵐ t ∂Replica.unit, |pair (vec y) t-z.up t| ≤ δ := by
    filter_upwards [h,inside_unit] with t ht hu
    rwa [hy _ hu]
  have h₁ (n : ℕ) : ∀ᵐ T ∂Tree.law (degree i), Low c (amp c n) n →
      |early c y i T n - z.spin c (degree i) T| ≤ allowance c (amp c n) 0 δ i := by
    by_cases hn' : Low c (amp c n) n
    · filter_upwards [z.near_mark hn hz hc hn'.1 ho y hδ he i] with T ht h'
      rwa [early,dite_eq_left h']
    exact Eventually.of_forall fun _ h' => False.elim (hn' h')
  have ht := (show Continuous (fun t => allowance c t 0 δ i) by
    unfold allowance; fun_prop).tendsto 0
  filter_upwards [ae_all_iff.mpr h₁,good_ae (degree i)] with T hT hv
  apply le_of_tendsto_of_tendsto ((s.weak_limit ho y hy hc hv).sub_const _).abs (ht.comp (amp_limit c))
  exact (amp_low hc).mono fun n hn => hT n hn

end
end OddSpin.Layer
