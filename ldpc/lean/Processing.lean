import OnePool.Statement
open OnePool Selection Real Finset Filter Topology
noncomputable section
namespace Codes.MAP
variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
abbrev Law := Selection.Dist

theorem log_cost (p q : Law X) {u : X → ℝ} (hu : 0 ≤ u)
    (hs : ∀ i, u i ≠ 0 → q i ≠ 0) :
    weighted p entropy u ≤ -∑ i, u i * log (q i) := by
  rw [weighted_eq _ _ hu]
  rcases (total_nn hu).eq_or_lt with he|he
  · rw [← he,zero_of_total hu he.symm]
    simp
  have hh : ∀ i, posterior p u i ≠ 0 → q i ≠ 0 := by
    intro i hi
    apply hs
    rw [← post_mul p hu i]
    exact mul_ne_zero he.ne' hi
  have ht := mul_le_mul_of_nonneg_left (entropy_le hh) he.le
  rw [mul_neg,Selection.Dist.E,mul_sum] at ht
  simp_rw [← mul_assoc,post_mul p hu] at ht
  exact ht

theorem cost_eq (p : Law X) {u : X → ℝ} (hu : 0 ≤ u) :
    weighted p entropy u = -∑ i, u i * log (posterior p u i) := by
  rw [weighted_eq _ _ hu,entropy,Selection.Dist.E,mul_neg,mul_sum]
  simp_rw [← mul_assoc,post_mul p hu]

theorem merge_columns (p : Law X) (u : A → X → ℝ) (hu : ∀ a, 0 ≤ u a) :
    ∑ a, weighted p entropy (u a) ≤ weighted p entropy (fun i => ∑ a, u a i) := by
  let v := fun i => ∑ a, u a i
  have hv : 0 ≤ v := fun i => sum_nonneg (fun a _ => hu a i)
  rw [cost_eq p hv]
  have hs (a : A) (i : X) (hi : u a i ≠ 0) : posterior p v i ≠ 0 := by
    have hh : 0 < v i := (lt_of_le_of_ne (hu a i) (Ne.symm hi)).trans_le
      (single_le_sum (f:=fun a => u a i) (fun a _ => hu a i) (mem_univ a))
    intro hz
    rw [← post_mul p hv i,hz,mul_zero] at hh
    exact (lt_irrefl _ hh)
  refine (sum_le_sum (s:=univ) (fun a _ => log_cost p _ (hu a) (hs a))).trans_eq ?_
  rw [sum_neg_distrib,sum_comm]
  simp_rw [v,sum_mul]

def After (U : X → Law A) (V : X → Law B) (D : A → Law B) :=
  ∀ x b, V x b = ∑ a, U x a * D a b

theorem processing (p : Law X) (U : X → Law A) (V : X → Law B) (D : A → Law B)
    (hd : After U V D) : conditionalEntropy p U ≤ conditionalEntropy p V := by
  have eq (Y : Type) [Fintype Y] (W : X → Law Y) :
      conditionalEntropy p W = ∑ y, weighted p entropy (fun i => p i * W i y) := by
    refine sum_congr rfl fun y _ => ?_
    exact (mass_log p (show 0 ≤ (fun i => p i * W i y) from
      fun _ => mul_nonneg (p.nn _) ((W _).nn _))).symm
  rw [eq A U,eq B V]
  let u := fun a i => p i * U i a
  have hu (a : A) : 0 ≤ u a := fun i => mul_nonneg (p.nn _) ((U i).nn _)
  have he (b : B) : ∑ a, D a b * weighted p entropy (u a) ≤
      weighted p entropy (fun i => p i * V i b) := by
    have hh := merge_columns p (fun a => D a b • u a)
      (fun a => smul_nonneg ((D a).nn b) (hu a))
    simp_rw [weighted_scale p entropy (hu _) ((D _).nn _)] at hh
    refine hh.trans_eq (congrArg (weighted p entropy) (funext fun i => ?_))
    rw [hd i b,mul_sum]
    apply sum_congr rfl
    intro a _
    simp [Pi.smul_apply,smul_eq_mul,u]
    ring
  refine le_trans (le_of_eq ?_) (sum_le_sum fun b _ => he b)
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul,(D a).one,one_mul]
end Codes.MAP
