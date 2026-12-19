module
public import Occupy.Scale
public import Occupy.Dual

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

open Finset

def frac (r s : ℕ) := log ((r+s).choose r) / total r s

theorem rate {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    1 < 2*frac r s ∧ frac r s < 1 ∧ log ((r+s).choose r) = frac r s * total r s := by
  have d := total_pos (show 0 < (r:ℝ) by positivity) (show 0 < (s:ℝ) by positivity)
  rw [frac,← mul_div_assoc,lt_div_iff₀ d,div_lt_iff₀ d,div_mul_cancel₀ _ d.ne',one_mul]
  exact ⟨sub_pos.mp (excess_pos r s hr hs hk),strict_binom r s hr hs,rfl⟩

def coeff (r s m j : ℕ) :=
  ∑ f : Fin m → Fin (r+1) with (∑ i, (f i).val) = j,
      ∏ i, r.choose (f i).val * s.choose (f i).val

theorem prod_mass (r s m : ℕ) (c u : ℝ) :
    mass r s c u ^ m = ∑ f : Fin m → Fin (r+1), ∏ i, term r s c u (f i) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => Fin (r+1))
    (fun _ j => term r s c u j)
  simpa only [Fin.sum_univ_eq_sum_range (term r s c u) (r+1),prod_const,
    card_univ,Fintype.card_fin,mass] using h

theorem coeff_le (r s m j : ℕ) (c u : ℝ) :
    (coeff r s m j:ℝ) * exp (-2*c*u*j) ≤ mass r s c u ^ m := by
  rw [coeff,prod_mass]
  push_cast
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun f : Fin m → Fin (r+1) => ∑ i, (f i).val = j) univ)
    (fun i _ _ => by unfold term; positivity))
  apply sum_le_sum
  intro f hf
  rw [← (mem_filter.mp hf).2,Nat.cast_sum,mul_sum,exp_sum,← prod_mul_distrib]
  rfl

theorem coeff_zero (r s m : ℕ) : coeff r s m 0 = 1 := by
  have h : (univ.filter (fun f : Fin m → Fin (r+1) => ∑ i, (f i).val = 0)) =
      {fun _ => (0:Fin (r+1))} := by
    ext f
    simp only [mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro h
      funext i
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=fun j => (f j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.le)
    · rintro rfl
      simp
  rw [coeff,h]
  simp

/-- An exact coefficient bound with no scalar inequality assumed. -/
theorem coefficient_bound (r s m j : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hk : 3 ≤ r+s) (hm : 0 < m) (h : (j:ℝ)/m ≤ r*s/((r:ℝ)+s)) :
    (coeff r s m j : ℝ) ≤ exp ((m:ℝ) * (frac r s * entropy r s (j/m))) := by
  by_cases j0 : j = 0
  · simp [j0,coeff_zero,entropy,total]
  have pm : (0:ℝ) < m := by positivity
  obtain ⟨a,b,d⟩ := rate hr hs hk
  obtain ⟨u,-,bound⟩ := tilt (r:=r) (s:=s) (by positivity) (by positivity) a b d.le
    (by positivity) h
  have l := mul_le_mul_of_nonneg_left bound pm.le
  rw [mul_add,show (m:ℝ) * (2*frac r s*u*(j/m))=2*frac r s*u*j by field_simp] at l
  apply le_of_mul_le_mul_right _ (exp_pos (-2*frac r s*u*j))
  refine (coeff_le r s m j (frac r s) u).trans ?_
  rw [← exp_add,← exp_log (mass_pos r s (frac r s) u),← exp_nat_mul,exp_le_exp]
  linarith only [l]

end
end Occupy

