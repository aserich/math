module
public import Bethe.Readout

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {v : T.V} {u : S.V} {i j r k s : ℕ} {P : Paint} {Q : Palette}
  {c W δ : ℝ} {d : ℕ}

variable {L p w : ℝ}

theorem coin_entropy (hp : UnitProb p) : (coin p hp).H = h p := by
  rw [Dist.H,Fintype.sum_bool];rfl

theorem h_bounds (hp : UnitProb p) : h p ∈ Set.Icc (0:ℝ) 2 := by
  rw [← coin_entropy hp]
  exact ⟨Dist.H_nonneg _,by simpa using (coin p hp).H_le⟩

theorem reward_le (hp : UnitProb p) (hw : 0 < w) : reward w p ≤ 0 := by
  have hh := site_bound zero_lt_one (log w) hp
  rw [site,exp_log hw,log_one,add_comm w 1] at hh
  unfold reward; linarith only [hh]

theorem reward_abs (hp : UnitProb p) (hw : 0 < w)
    (hl : |log w| ≤ L) (hW : w ≤ W) : |reward w p| ≤ L+W := by
  rw [abs_of_nonpos (reward_le hp hw),reward]
  have hh := log_le_sub_one_of_pos (show 0 < 1+w by positivity)
  have he : |p*log w| ≤ L := by
    rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hl
  linarith only [hh,hW,(abs_le.mp he).1,(h_bounds hp).1]

namespace Tree

structure Box (T : Tree) (Q : Palette) (d : ℕ) (W L : ℝ) : Prop where
  bounded : T.Bounded W
  exact : T.Exact Q
  cap : T.Cap d
  log_nn : 0 ≤ L
  log_ok : ∀ v, ∀ i ∈ T.ports v, 0 < T.w v i ∧ |log (T.w v i)| ≤ L

theorem Box.seeds (h : T.Box Q d W L) : T.seeds.Box Q d W L :=
  ⟨⟨h.bounded.1,fun v => h.bounded.2.1 v.1,fun v => h.bounded.2.2 v.1⟩,
    ⟨fun v => h.exact.1 v.1,fun v => h.exact.2 v.1⟩,
    fun v => h.cap v.1,h.log_nn,fun v => h.log_ok v.1⟩

theorem Box.edges {G : Graph} {M : Model G} (h : T.Box Q d W L) (hp : Copies M T)
    (e : G.E) : 0 < M.w e ∧ |log (M.w e)| ≤ L := by
  obtain ⟨v,i,hi,he⟩ := hp.edge e
  rw [he];exact h.log_ok _ _ hi

theorem Box.copies {G : Graph} {M : Model G} (h : T.Box Q d W L) (hp : Copies M T)
    (hd : G.bounded d) (h0 : Q.eval 0 = 0) : M.unroll.Box Q d W L := by
  refine ⟨M.unroll_bounded (hp.marks h.bounded),hp.exact h.exact h0,M.unroll_cap hd,h.log_nn,?_⟩
  intro v i hi
  obtain ⟨z,_,rfl⟩ := mem_image.mp hi
  change 0 < M.portWeight _ ∧ |log (M.portWeight _)| ≤ L
  rw [M.portWeight_num]
  exact h.edges hp _

theorem Box.star {a : T.V → ℕ → ℝ} (h : T.Box Q d W L) (ha : ∀ i ∈ T.ports v, UnitProb (a v i)) :
    |T.star (fun x i => reward (T.w x i) (a x i)) v| ≤ d*(L+W) := by
  refine (T.star_bound (L:=L+W) (fun i hi => reward_abs (ha i hi)
    (h.log_ok _ _ hi).1 (h.log_ok _ _ hi).2 (h.bounded.2.2 _ _))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap _)) (add_nonneg h.log_nn h.bounded.1)

end Tree

namespace Plan
def bound (c : ℝ) (d : ℕ) (W L : ℝ) := W + log (1+c) + d*(L+W)/2

theorem bound_nn (hc : 0 < c) (d : ℕ) (hW : 0 ≤ W) (hL : 0 ≤ L) :
    0 ≤ bound c d W L := by
  have hl := log_nonneg (le_add_of_nonneg_right hc.le : 1 ≤ 1+c)
  unfold bound;positivity

variable (B : Plan)
theorem point_bound (X : T.Decor) (h : T.Box Q d W L) (hc : 0 < c) (k : ℕ) (v : T.V) :
    |B.point X c k v| ≤ bound c d W L := by
  have ht := ((B.mask X).tree.bonus_bounds hc k v)
  have hb := ht.2.trans ((B.mask X).tree.corr_bounds hc v).2
  have hh : |T.star (B.pay X) v| ≤ d*(L+W) :=
    h.star (a:=B.prob X) (fun _ _ => B.unit _)
  rw [point,bound]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (add_nonneg (T.hb _) ht.1)]
    exact add_le_add (h.bounded.2.1 _) hb
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem avg_bound (h : T.Box Q d W L) (hc : 0 < c) (k : ℕ) (v : T.V) :
    |B.avg T c k v| ≤ bound c d W L := by
  have h0 := bound_nn hc d h.bounded.1 h.log_nn
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (C:=bound c d W L)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs];exact B.point_bound T.random h.seeds hc k (v,z))
    |>.trans_eq (by simp)

def score (T : Tree) (c : ℝ) (k : ℕ) := ∫ v, B.avg T c k v ∂T.μ

theorem score_eq (h : T.Box Q d W L) (hc : 0 < c) (k : ℕ) :
    B.score T c k = ∫ x, B.point T.random c k x ∂T.seeds.μ :=
  (integral_prod (μ:=T.μ) (ν:=Labels.law) _
    (int_bound (B.point_meas T.random _ _) (B.point_bound T.random h.seeds hc k))).symm

theorem score_close (h : T.Box Q d W L) (h' : S.Box Q d W L)
    (hw : S.Within T Q.toPaint s δ) (hc : 0 < c) (hr : B.r+k+1 ≤ s) :
    |B.score S c k - B.score T c k| ≤ δ*(bound c d W L+1) :=
  hw.apply (H:=fun U => U.Box Q d W L) (bound_nn hc _ h.bounded.1 h.log_nn) hr h h'
    (fun U _ => B.avg U c k) (fun _ hu => B.avg_bound hu hc k)
    (fun _ _ h₁ h₂ _ _ he => B.avg_eq h₁.exact h₂.exact he)
end Plan
end
end Bethe
