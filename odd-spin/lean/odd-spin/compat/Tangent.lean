-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Influence

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Fusion

open PartOneProof.Kernel

open Batch Counts

variable {A α β : Type} [Fintype α] [Fintype β]

def site (d : ℝ≥0) (P : FiniteLaw α) (f : α → A) (G : List A → ℝ) :=
  randomLength d P (fun z => G (z.map f))

lemma approx_tangent (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β) (g : β → A)
    {G : List A → ℝ} {B : ℝ} (h : Regular G B) (hg : Represented (defect G))
    {d : ℝ≥0} (k : ℕ) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1) (hd : r*(2^k:ℕ) = (d:ℝ)) :
    site d Q g G - site d P f G ≤ (d:ℝ) * site d P f (grad G P f Q g) +
      (6*B*d + 4*B*(d:ℝ)^2)*r := by
  let x := optional P f hr hs
  let y := optional Q g hr hs
  let D := grad G P f Q g
  let n := 2^k
  have hn : 0 < n := by unfold n; positivity
  have hd' : (n:ℝ)*r = d := (mul_comm ..).trans hd
  have hn' := Nat.sub_add_cancel (show 1 ≤ n from hn)
  have he := dyadic_tangent G h.order hg x y k
  rw [grad_dir h.order,avg_mul,← mul_assoc,hd'] at he
  have hu := approx_regular Q g hr hs n hn hd h
  have hv := approx_regular P f hr hs n hn hd h
  have hk : Lips D (2*B) := grad_lips h.order h.cost P f Q g
  have ha := approx_batch P f hr hs n hn hd (by have := h.pos; positivity) (grad_sym h.order P f Q g) hk
  have hb := drop_one P f hr hs (n-1) hk
  rw [hn'] at hb
  have ht := (abs_le.mp (abs_sub_le _ _ _ |>.trans
    (add_le_add (show |(x.rep (n-1)).avg D - (x.rep n).avg D| ≤ r*(2*B) by
      rwa [abs_sub_comm]) ha))).2
  have hc : 2*B*n*r^2 = 2*B*(d:ℝ)*r := by rw [← hd']; ring
  have hc' : 2*(2*B)*n*r^2 = 4*B*(d:ℝ)*r := by rw [← hd']; ring
  rw [hc'] at ht
  rw [hc] at hu hv
  unfold site
  unfold x D n at ht
  unfold x y at he
  unfold n at hu hv
  linarith only [he,(abs_le.mp hu).1,(abs_le.mp hv).2,mul_le_mul_of_nonneg_left ht d.coe_nonneg]

theorem tangent (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β) (g : β → A)
    {G : List A → ℝ} {B : ℝ} (h : Regular G B) (hg : Represented (defect G))
    {d : ℝ≥0} (hd : 0 < d) :
    site d Q g G - site d P f G ≤ (d:ℝ) * site d P f (grad G P f Q g) := by
  have ht : Tendsto (fun k : ℕ => (d:ℝ)/((2^k:ℕ):ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hx := (ht.const_mul (6*B*d + 4*B*(d:ℝ)^2)).const_add ((d:ℝ)*site d P f (grad G P f Q g))
  rw [mul_zero,add_zero] at hx
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hx ?_
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with k hk
  exact approx_tangent P f Q g h hg k (by positivity) hk.le (div_mul_cancel₀ _ (by positivity))

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
