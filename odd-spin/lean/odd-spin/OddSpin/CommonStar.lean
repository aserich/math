module
public import OddSpin.ContactLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Continuity, weak interaction estimates and the fixed-point constraint -/

open Moment Set
variable {a c : ℝ} {k : ℕ} {x y v w : Box forest} {u z : ℕ → Box forest}

lemma star_limit (hc : 0 ≤ c) (ha : Tiny a)
    (hu : ∀ n, u n ∈ domain) (hx : x ∈ domain) (h : Approaches u x) :
    Tendsto (fun n => S c a (u n)) atTop (𝓝 (S c a x)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) (show Tendsto (fun n => c/2*gap (u n) x) atTop (𝓝 0) by
      simpa using (approach_gap (fun n => (hu n).1) hx.1 h).const_mul (c/2)))
  rw [Real.dist_eq]
  exact (solution_graph hc ha (hu n)).value (solution_graph hc ha hx) hc

lemma record_site (hc : 0 ≤ c) (ha : Tiny a) (z : Record) :
    S c a z.box = z.site c ha :=
  tendsto_nhds_unique ((solution_graph hc ha z.mem).star_limit (u:=fun _ => z)
    hc (constant_approaches _)) tendsto_const_nhds

lemma record_out (hc : 0 ≤ c) (ha : Tiny a) (z : Record) :
    Same (R c a z.box) (z.out c ha) :=
  unique_limit (fun _ => (z.out_mem c ha).1) (mark hc ha z.mem).1 (z.out_mem c ha).1
    ((solution_graph hc ha z.mem).out_limit (u:=fun _ => z) hc (constant_approaches _))
      (constant_approaches _)

lemma star_game_limit (hc : 0 ≤ c) (ha : Tiny a) (k : ℕ)
    (hu : ∀ n, u n ∈ domain) (hz : ∀ n, z n ∈ domain)
    (hx : x ∈ domain) (hy : y ∈ domain) (h : Approaches u x) (g : Approaches z y) :
    Tendsto (fun n => game k c a (S c a) (u n) (z n)) atTop
      (𝓝 (game k c a (S c a) x y)) :=
  ((star_limit hc ha hz hy g).add
    ((dot_limit ha (fun n => (hu n).1) (fun n => (hz n).1) hx.1 hy.1 h g).const_mul _)).sub
    ((dot_limit ha (fun n => (hu n).1) (fun n => (hu n).1.pow k) hx.1 (hx.1.pow k) h
      (app_power (fun n => (hu n).1) hx.1 h k)).const_mul _)

theorem game_regular (hc : 0 ≤ c) (ha : Tiny a) (k : ℕ) :
    ContinuousGame domain (game k c a (S c a)) where
  reg _ hx _ hu _ hy h := star_game_limit hc ha k (fun _ => hx) hu hx hy (constant_approaches _) h
  cong _ hv x _ hx hy he :=
    tendsto_nhds_unique tendsto_const_nhds (star_game_limit hc ha k (fun _ => hv)
      (fun _ => hx) hv hy (constant_approaches _) ((constant_approaches x).same he))

lemma strict_touch (hc : 0<c) (ha : Tiny a) (hk : 0<k) (hx : x ∈ domain)
    (he : Same (R c a (x^k)) x) (hy : y ∈ domain) :
    game k c a (S c a) x y ≤ game k c a (S c a) x (x^k) ∧
    (game k c a (S c a) x (x^k) ≤ game k c a (S c a) x y → Same y (x^k)) := by
  have hp := domain_pow hx k hk
  have h := (solution_graph hc.le ha hp).contact (solution_graph hc.le ha hy) hc
  rw [he.dot_eq,dot_comm a x (y-_), dot_sub ha.open hy.1 hp.1 hx.1,
    dot_comm a y, dot_comm a (x^k)] at h
  unfold game
  exact ⟨by linarith [h.1],fun hl => h.2 (by linarith)⟩

lemma thermal_cost_limit (hc : 0≤c) (ha : Tiny a)
    (hu : ∀ n, u n ∈ domain) (hx : x ∈ domain) (h : Approaches u x) :
    Tendsto (fun n => remSite c (S c a) (u n)) atTop (𝓝 (remSite c (S c a) x)) := by
  unfold remSite
  apply (star_limit hc ha hu hx h).sub
  apply Tendsto.sub_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (((h 0).const_mul ((1:ℕ):ℝ)).const_mul c).div_const 2
  simp only [mul_zero,zero_div] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  rw [Real.dist_eq]
  exact (Heat.site_lip ((hu n).2.1.law 1 c) (hx.2.1.law 1 c) hc).trans
    (div_le_div_of_nonneg_right (Heat.law_bound 1 hc (hu n).2.1.toProfile hx.2.1.toProfile)
      (by norm_num))

theorem completed_cost (hc : 0<c) (ha : Tiny a) {C : ℝ}
    (h₁ : 3*c/2 ≤ C) (h₂ : errCoeff c ≤ C) :
    SiteEst domain c a C (S c a) where
  value x hx := by
    obtain ⟨u,hu⟩ := hx.2.2
    refine le_of_tendsto (thermal_cost_limit hc.le ha (fun n => (u n).mem) hx hu).abs
      (Eventually.of_forall fun n => ?_)
    dsimp only [remSite]
    rw [record_site hc.le ha]
    exact (site_value (u n).grid hc ha _).trans
      ((show c * (3*a^2) / 2 = 3*c/2*a^2 by ring).le.trans
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)))
  lip x hx y hy := by
    obtain ⟨M,hM,X,Y,hx',hy'⟩ := simultaneous hx hy
    let u (n : ℕ) : Record := ⟨_,hM n,X n⟩
    let v (n : ℕ) : Record := ⟨_,hM n,Y n⟩
    apply le_of_tendsto_of_tendsto
      ((thermal_cost_limit hc.le ha (fun n => (u n).mem) hx hx').sub
        (thermal_cost_limit hc.le ha (fun n => (v n).mem) hy hy')).abs
      ((gap_cont (fun n => (u n).cube) (fun n => (v n).cube) hx.1 hy.1 hx' hy').const_mul (C*a^2))
    refine Eventually.of_forall fun n => ?_
    dsimp only [remSite]
    rw [record_site hc.le ha, record_site hc.le ha]
    exact (site_cost (hM n) hc ha (Y n) (X n)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (gap_nn ..))


end
end OddSpin.Layer
