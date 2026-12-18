module
public import Erasure.Enumerate
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n u : ℕ} {σ : Matching n 6} {x : Words n 2} {s : Mask n 2}
    {V : Finset (Fin n × Fin 2)} {T : Finset (Fin n)}
open scoped Classical

def radius := min (1/2:ℝ) ((1/2/(27*exp 3))^2)

theorem radius_pos : 0 < radius := by unfold radius;positivity

theorem radius_small : radius ≤ 1/2 := min_le_left _ _

def part (n u : ℕ) := if 0 < u ∧ (u:ℝ) ≤ radius*n then majorant n u else 0

def smallCode (n : ℕ) (σ : Matching n 6) :=
  ∃ x ∈ solutions bits36 checks σ, 0 < (support x).card ∧
    ((support x).card:ℝ) ≤ radius*n

theorem part_nonneg (n u : ℕ) : 0 ≤ part n u := by
  unfold part majorant;split <;> positivity

theorem dominated (n u : ℕ) : part n u ≤ (1/2:ℝ)^u := by
  unfold part majorant
  split
  next h =>
    have hn : (0:ℝ) < n := by
      by_contra! hh
      have hh' := mul_nonpos_of_nonneg_of_nonpos radius_pos.le hh
      exact (not_le_of_gt (Nat.cast_pos.mpr h.1 : (0:ℝ)<u)) (h.2.trans hh')
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 27*exp 3)]
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity,((div_le_iff₀ hn).mpr h.2).trans (min_le_right _ _)⟩
  positivity

theorem series_limit :
    Tendsto (fun n => ∑' u, part n u) atTop (𝓝 0) := by
  have ht (u) : Tendsto (fun n => part n u) atTop (𝓝 0) := by
    by_cases h : 0 < u
    · have ha : Tendsto (fun n : ℕ => (u:ℝ)/n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hh : Tendsto (fun n => majorant n u) atTop (𝓝 0) := by
        simpa only [majorant,sqrt_zero,mul_zero,zero_pow h.ne'] using!
          (ha.sqrt.const_mul (27*exp 3)).pow u
      exact squeeze_zero (fun _ => part_nonneg _ _) (fun n => by
        unfold part;split
        · exact le_rfl
        unfold majorant;positivity) hh
    simp [part,h]
  simpa only [tsum_zero] using! tendsto_tsum_of_dominated_convergence
    (f := part) (g := fun _ => 0)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ht
    (Eventually.of_forall fun n u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (part_nonneg _ _)];exact dominated _ _)

theorem code_bound (n : ℕ) : chance (smallCode n) ≤ ∑' u, part n u := by
  let S := (range (n+1)).filter fun u : ℕ => 0 < u ∧ (u:ℝ) ≤ radius*n
  have he (u : ℕ) (h : (u:ℝ) ≤ radius*n) : 2*u ≤ n := by
    have hh := h.trans (mul_le_mul_of_nonneg_right radius_small (Nat.cast_nonneg _))
    exact_mod_cast (show 2*(u:ℝ) ≤ n by linarith)
  have hw (σ : Matching n 6) (h : smallCode n σ) : ∃ u ∈ S, possible n u σ := by
    obtain ⟨x,hx,hp,hh⟩ := h
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (by have := he _ hh;omega),hp,hh⟩,x,hx,rfl⟩
  have hs : Summable (part n) := Summable.of_nonneg_of_le (part_nonneg _) (dominated _)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine (union_bound S (possible n) hw).trans ((sum_le_sum ?_).trans
    (hs.sum_le_tsum S (fun _ _ => part_nonneg _ _)))
  intro u hu
  obtain ⟨_,hh⟩ := mem_filter.mp hu
  rw [part,ite_eq_left hh]
  exact short_bound ⟨hh.1,he u hh.2⟩

theorem distance : Tendsto (fun n => chance (smallCode n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => chance_nn _) code_bound series_limit


end
end OnePool.Erasure
