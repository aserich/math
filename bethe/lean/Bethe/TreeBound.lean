module
public import Bethe.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

theorem log_over : Tendsto (fun R : ℕ => log (2+R:ℝ)/(R:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun R : ℕ => 2+(R:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) hn
  have hx := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha
  have hy : Tendsto (fun R : ℕ => (2:ℝ)/R+1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hn).add_const 1
  have ht := hx.mul hy
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
  simp only [Function.comp_apply,id]
  field_simp

theorem eps_limit : Tendsto eps atTop (𝓝 0) :=
  log_over.rpow_const_nhds_zero (by norm_num : (0:ℝ)<1/4)

theorem vanishes {f : ℕ → ℝ} {C : ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ R : ℕ, 0 < R → ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, f i ≤ C * (eps R + g i)) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have ht : Tendsto (fun R => C*eps R) atTop (𝓝 0) := by simpa using eps_limit.const_mul C
  obtain ⟨R,hR,hδ⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually_lt_const hd)).exists
  obtain ⟨g,hg,hb⟩ := h R hR
  have he : Tendsto (fun i => C*(eps R+g i)) atTop (𝓝 (C*eps R)) := by
    simpa using (hg.const_add (eps R)).const_mul C
  filter_upwards [hb,he.eventually_lt_const hδ] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hf i)]
  exact hi.trans_lt hi'

namespace Graph

theorem degree_cap (G : Graph) : ∃ d, G.bounded d :=
  ⟨∑ i, G.degree i,fun i => single_le_sum (f:=G.degree) (fun _ _ => Nat.zero_le _) (mem_univ i)⟩

end Graph

namespace Model

variable {G : Graph} (M : Model G) {d g : ℕ}

theorem lower_bound : M.bethe ≤ M.pressure := lower M.hc M.hb M.hw

theorem finite_tree (ht : G.Tree) : M.pressure = M.bethe := by
  obtain ⟨d,hd⟩ := G.degree_cap
  have hlim : Tendsto (fun r => M.bethe + upperC d M.c * eps r) atTop (𝓝 M.bethe) := by
    simpa using (eps_limit.const_mul (upperC d M.c)).const_add M.bethe
  refine le_antisymm (ge_of_tendsto hlim ?_) M.lower_bound
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  simpa [badN,ht.clear] using (M.finite_upper hd hr).1

def girthError (g : ℕ) := (log (g:ℝ)/(g:ℝ)) ^ (1/4:ℝ)

theorem girth_pow (hg : 3 ≤ g) : (girthError g)^4 = log (g:ℝ)/g := by
  have hn : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  unfold girthError
  rw [← Real.rpow_mul_natCast (div_nonneg (log_nonneg hn) (Nat.cast_nonneg _))]
  norm_num

theorem girth_pos (hg : 3 ≤ g) : 0 < girthError g := by
  have hn : 1 < (g:ℝ) := by exact_mod_cast (show 1 < g by omega)
  exact Real.rpow_pos_of_pos (div_pos (log_pos hn) (by linarith)) _

theorem girth_bound (hd : G.bounded d) (hg : 3 ≤ g) (ht : G.GirthAtLeast g) :
    M.pressure - M.bethe ≤ 3*(upperC d M.c + log (1+M.c)) * girthError g := by
  have hp := girth_pos hg
  have hc := M.upperC_pos d
  have hq := log_nonneg (le_add_of_nonneg_right (a:=(1:ℝ)) M.hc.le)
  have h0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hl := log_nonneg (show 1 ≤ (g:ℝ) by exact_mod_cast (show 1 ≤ g by omega))
  rcases lt_or_ge g 18 with h|h
  · have hm : (1:ℝ)/3 ≤ girthError g := by
      apply le_of_pow_le_pow_left₀ (n:=4) (by decide) hp.le
      rw [girth_pow hg,le_div_iff₀ h0]
      have hh : (1:ℝ)/2 ≤ log g := log_two_half.trans
        (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ g by omega)))
      linarith only [hh,show (g:ℝ)<18 by exact_mod_cast h]
    exact (gap_bounds M.hc M.hb M.hw).2.trans (by
      linarith only [mul_le_mul_of_nonneg_left hm hq,mul_pos hc hp])
  let r := g/18
  have hr : 0 < r := by unfold r;omega
  have hlr : log (2+r:ℝ) ≤ log g := log_le_log (by positivity)
    (by exact_mod_cast (show 2+r ≤ g by unfold r;omega))
  have hv : eps r ≤ 3*girthError g := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [eps_pow hr,mul_pow,girth_pow hg,← mul_div_assoc,div_le_div_iff₀ (by positivity) h0]
    have he : (g:ℝ) ≤ 81*r := by exact_mod_cast (show g ≤ 81*r by unfold r;omega)
    linarith only [mul_le_mul_of_nonneg_right hlr h0.le,mul_le_mul_of_nonneg_left he hl]
  have hu := (M.finite_upper hd hr).1
  rw [ht.bad_zero (by unfold r;omega : 2*(2*r+6)+1 < g),zero_div,add_zero] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hv hc.le,mul_nonneg hq hp.le]

end Model
end
end Bethe
