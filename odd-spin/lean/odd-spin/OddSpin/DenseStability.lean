module
public import OddSpin.DenseSplit

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica

/-! # Stability of the dense optimum
We obtain L¹ convergence without invoking sequential compactness for
monotone quantiles. In particular the split is recovered from cost alone.
-/

lemma cost_comparison {X : Type*} {l : Filter X} {y z : X → ℝ → ℝ}
    {k : ℕ} {c L : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ x in l, Profile (y x)) (g : ∀ᶠ x in l, Profile (z x))
    (he : Tendsto (fun x => diff (y x) (z x)) l (𝓝 0))
    (hu : Tendsto (fun x => cost k c (y x)) l (𝓝 L)) :
    Tendsto (fun x => cost k c (z x)) l (𝓝 L) := by
  have hi := he.const_mul (c*k/2+|penalty k c/2| * (k+1))
  rw [mul_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto _ _ (𝓝 L) from (sub_zero L) ▸ hu.sub hi)
    (show Tendsto _ _ (𝓝 L) from (add_zero L) ▸ hu.add hi) ?_ ?_
  · filter_upwards [h,g] with x hx gx
    linarith [(abs_le.mp (cost_bound k hc hx gx)).2]
  · filter_upwards [h,g] with x hx gx
    linarith [(abs_le.mp (cost_bound k hc hx gx)).1]

namespace Reference
variable {k : ℕ} (A : Reference k) {X : Type*} {l : Filter X} {y : X → ℝ → ℝ}

theorem convergence (hk : 0 < k) (hy : ∀ᶠ x in l, CDF (y x))
    (he : Tendsto (fun x => cost k A.c (y x)) l (𝓝 (cost k A.c A.star))) :
    Tendsto (fun x => (A.mark (y x)).val) l (𝓝 A.m.val) ∧
    Tendsto (fun x => diff (y x) A.star) l (𝓝 0) := by
  have ht : Tendsto (fun x => diff (y x) (A.snap (y x))) l (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun _ =>
      hr.trans_le (diff_nonneg _ _),fun ε hε => ?_⟩
    obtain ⟨r,hr,h⟩ := A.round_est hk (half_pos hε)
    have hu := (((he.sub_const (cost k A.c A.star)).const_mul 2).div_const r).const_add (ε/2)
    rw [sub_self,mul_zero,zero_div,add_zero] at hu
    filter_upwards [hy,hu.eventually (gt_mem_nhds (half_lt_self hε))]
      with x h₁ h₂ using (h _ h₁).trans_lt h₂
  have hh := cost_comparison A.hc.le (hy.mono fun _ h => h.toProfile)
    (Eventually.of_forall fun x => (A.snap_cdf (y x)).toProfile) ht he
  have hm : Tendsto (fun x => (A.mark (y x)).val) l (𝓝 A.m.val) := by
    refine A.mass_limit hk (r:=fun x => A.mark (y x)) (hh.congr' ?_)
    exact Eventually.of_forall fun x =>
      plateau_cost (A.mark (y x)) hk A.hc.le ⟨A.hq.1.le,A.hq.2.le⟩
  refine ⟨hm,?_⟩
  have hs := ht.add ((hm.sub_const A.m.val).abs.mul_const A.q)
  rw [sub_self,abs_zero,zero_mul,zero_add] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun x => diff_nonneg _ _) ?_
  filter_upwards [hy] with x h
  rw [← plateau_dist _ _ (show A.q ∈ Icc (0:ℝ) 1 from ⟨A.hq.1.le,A.hq.2.le⟩)]
  exact diff_triangle h.toProfile (A.snap_cdf _).toProfile A.star_cdf.toProfile

theorem unique (hk : 0 < k) {q : ℝ → ℝ} (h : CDF q)
    (he : cost k A.c q = cost k A.c A.star) : q =ᵐ[unit] A.star := by
  have he' : Tendsto (fun _ : ℕ => cost k A.c q) atTop (𝓝 (cost k A.c A.star)) := by
    rw [he]; exact tendsto_const_nhds
  have hh := (A.convergence hk (y:=fun _ => q) (Eventually.of_forall fun _ => h) he').2
  have hd : diff q A.star = 0 := tendsto_nhds_unique tendsto_const_nhds hh
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg (q t-A.star t))
    (h.mean.sub A.star_cdf.mean).abs).mp hd
  filter_upwards [hz] with t ht
  exact sub_eq_zero.mp (abs_eq_zero.mp ht)

end Reference

/-- Lemma 11.1, with the strict off-support sign and the AT bound
in Reference. The last conclusion recovers the location of the jump. -/
theorem dense_point (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : Reference k, (∀ q, CDF q → cost k A.c A.star ≤ cost k A.c q) ∧
      (∀ q, CDF q → cost k A.c q = cost k A.c A.star → q =ᵐ[unit] A.star) ∧
      ∀ y : ℝ → ℝ → ℝ, (∀ᶠ a in 𝓝[>] 0, CDF (y a)) →
        Tendsto (fun a => cost k A.c (y a)) (𝓝[>] 0) (𝓝 (cost k A.c A.star)) →
        Tendsto (fun a => (A.mark (y a)).val) (𝓝[>] 0) (𝓝 A.m.val) ∧
          Tendsto (fun a => diff (y a) A.star) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A⟩ := find_reference hk
  have hp : 0 < k := by omega
  exact ⟨A,fun _ h => A.minimum hp h.toProfile,fun _ => A.unique hp,fun _ => A.convergence hp⟩

end
end OddSpin.Heat

