module
public import Occupy.Mix

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def diff (A : Batch r s d) (j : ℕ) := loc A j - mid r s
def L (A : Batch r s d) (j : ℕ) := colLaw r s A.m (d*j)

theorem chance_tilt (A : Batch r s d) (j : ℕ) (u : ℝ) :
    L A j * exp (A.m * u * diff A j) =
    (∑ f : Word r A.m with count f = d*j, chance s u f) * exp (A.m * mgLog r s u) := by
  rw [chance_count,mgLog,mul_sub,mul_sub,exp_sub,exp_sub,exp_nat_mul,exp_nat_mul,
    exp_log (mg_pos _ _ _), exp_log (comb_pos _ _)]
  rw [diff,mul_sub,mul_assoc, mul_left_comm (↑A.m : ℝ) u,loc_mul,exp_sub,L,colLaw,Nat.cast_mul]
  have h := mg_pos r s u
  have g := comb_pos r s
  rw [mul_assoc (A.m:ℝ) u]
  field_simp

theorem tilt_bound [NeZero d] (A : Batch r s d) (S : Finset ℕ) (u : ℝ) :
    ∑ j ∈ S, L A j * exp (A.m * u * diff A j) ≤
      res r s A.m u (0:ZMod d) * exp (A.m * mgLog r s u) := by
  let T (j : ℕ) := univ.filter (fun f : Word r A.m => count f = d*j)
  have he : (↑S : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ h
    exact disjoint_left.mpr fun f hf hg => h (Nat.eq_of_mul_eq_mul_left (NeZero.pos d)
      ((mem_filter.mp hf).2.symm.trans (mem_filter.mp hg).2))
  simp_rw [chance_tilt]
  rw [← sum_mul,← sum_biUnion he]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => chance_nn _ _ _)
  intro f hf
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
  exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hj).2]; simp⟩

theorem L_bound [NeZero d] (A : Batch r s d) (S : Finset ℕ) :
    ∑ j ∈ S, L A j ≤ res r s A.m 0 (0:ZMod d) := by
  simpa [mgLog,mg_zero] using tilt_bound A S 0

theorem all_tilts (P : Params r s d) (hc : rightCoeff r s < c) (hc0 : 0 < c)
    (ht : 0 < t) :
    ∃ δ > 0, ∀ᶠ A in large r s d, ∀ S : Finset ℕ,
      (∀ j ∈ S, |diff A j| ≤ δ) → ∀ u : ℝ,
      ∑ j ∈ S, L A j * exp (A.m * u * diff A j) ≤ (1/d+t) * exp (A.m * c * u^2) := by
  let : NeZero d := ⟨P.hd.ne'⟩
  obtain ⟨N,η,hη,h⟩ := res_uniform P.hr P.hs d ht
  obtain ⟨θ,hθ,g⟩ := mgLog_quadratic P.hr P.hs P.hk hc
  let b := min η θ
  have hb : 0 < b := lt_min hη hθ
  refine ⟨c*b,by positivity,large_iff.mpr ⟨N,?_⟩⟩
  intro X hm S hS u
  by_cases hu : |u| ≤ b
  · have hg := g u (le_trans hu (min_le_right _ _))
    refine (tilt_bound X S u).trans (mul_le_mul (h X.m hm u
      (le_trans hu (min_le_left _ _)) _) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hx := (L_bound X S).trans (h X.m hm 0 (by simpa using hη.le) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (exp_pos (X.m * c * u^2)).le)
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (colLaw_nonneg _ _ _ _)
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ |u| * |diff X j| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |u| * (c*|u|) := mul_le_mul_of_nonneg_left ((hS j hj).trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge hu) hc0.le)) (abs_nonneg _)
    _ = _ := by rw [mul_left_comm,← sq,sq_abs]
end
end Occupy
