module
public import Bethe.TreeBP
public import Bethe.Spread

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

variable {G : Graph} {M : Model G} {x : G.V → ℝ} {u v : G.Dart → ℝ} {i o : G.V}
  {z : G.Dart} {t s W : ℝ} {R k r : ℕ}


def Capped (M : Model G) (W : ℝ) := ∀ e, M.w e ≤ W

theorem tree_lower (hb : M.AtLeast t) (S : Finset G.V) (z : G.Dart) :
    t ≤ M.treeMsg (G.inner S) z :=
  (hb _).trans (M.local_lower _ _)

theorem local_spread (hc : M.c ≤ 1) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : M.AtLeast t) (hu : M.BP u)
    (h : G.Forest (G.ball o R)) (hr : r+k < R) (hz : G.close o r (G.src z)) :
    M.receive u z ≤ exp (spread M.c W t k) *
      M.receive (M.treeMsg (G.inner (G.ball o R))) z := by
  induction k generalizing r z with
  | zero =>
    rw [spread_zero]
    exact g_first M.hc hc (M.hw _) (hw _) ht ht' (tree_lower hb _ _) _
  | succ k ih =>
    have hs : G.close o (r+1) (G.src (G.rev z)) := by
      rw [src_rev]
      exact hz.hop ⟨_,G.dart_link z⟩
    have hW := (M.hw z.1).trans (hw _)
    rw [spread_succ]
    apply g_contract M.hc hc (M.hw _) (hw _) ht ht' (tree_lower hb _ _) (spread_pos _ hW ht _).le
    rw [hu,M.tree_step h (inner_ports hs (by omega))]
    apply bunch _ (M.hb _) (spread_pos _ hW ht _).le
    intro y hy
    exact ih (r:=r+1) (by omega) (by rw [(mem_children.mp hy).2];exact hs)

theorem good_mean (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : M.AtLeast t) (hx : M.Optimizer x)
    (h : G.Forest (G.ball o R)) (hr : 0 < R) :
    x o - M.plusMean o univ ∅ ≤ spread M.c W t (R-1) := by
  let D := G.inner (G.ball o R)
  have hf : M.plusMean o D ∅ ≤ M.plusMean o univ ∅ :=
    M.free_subset ∅ (subset_univ _) (M.clr_mono o)
  refine (sub_le_sub_left hf _).trans ?_
  rw [← local_spin,hx.spin]
  apply spin_scale M.hc hc ((M.hb _).trans (M.local_lower D _)) (spread_pos _ hW ht _).le
  rw [show D = G.inner (G.ball o R) from rfl,M.tree_root h (inner_ports (.self 0) hr)]
  apply bunch _ (M.hb _) (spread_pos _ hW ht _).le
  intro z hz
  exact local_spread hc hw ht ht' hb hx.bp h (r:=0) (by omega) (by rw [mem_ports.mp hz];exact .self _)

theorem tail_mean (M : Model G) (hb : M.AtLeast s) (i : G.V) :
    1 - M.plusMean i univ ∅ ≤ M.c * exp (-s) := by
  have h := (M.law univ ∅).mono (f:=fun A => 1 - M.clr i A) (g:=fun _ => M.c * exp (-s))
    (fun A => M.clr_tail i A ((hb i).trans (single_le_sum (f:=M.b)
      (fun j _ => M.hb j) (mem_comp.mpr (.refl i)))))
  rwa [Dist.sub,Dist.const,Dist.const] at h

theorem mean_bracket (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : t ≤ s) (hb : M.AtLeast s)
    (hx : M.Optimizer x) (hr : 0 < R) :
    (∑ i, x i) / G.n ≤ (∑ i, M.plusMean i univ ∅) / G.n +
      spread M.c W t (R-1) + G.badN R/G.n * exp (-s) := by
  have hd := spread_pos M.c hW ht (R-1)
  have hi (i : G.V) : x i - M.plusMean i univ ∅ ≤
      spread M.c W t (R-1) + (if G.Bad R i then exp (-s) else 0) := by
    by_cases h : G.Bad R i
    · rw [ite_eq_left h]
      exact ((sub_le_sub_right (hx.1 i).2 _).trans (M.tail_mean hb _)).trans
        ((mul_le_of_le_one_left (exp_pos _).le hc).trans (le_add_of_nonneg_left hd.le))
    rw [ite_eq_right h,add_zero]
    exact good_mean hc hW hw ht ht' (fun j => hs.trans (hb j)) hx (not_not.mp h) hr
  have hh := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ] at hh
  have ht0 := G.n_pos
  change (∑ i, x i) - (∑ i, M.plusMean i univ ∅) ≤ G.n * _ + G.badN R * exp (-s) at hh
  field_simp
  linarith only [hh]

end
end Bethe.Model
