module
public import OddSpin.SiteLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Identification of the diagonal two-player functional with J

All three signs below come from the same signed interaction logarithm.
There is no sign convention or assumption on convergence left over at
the one-level boundary. -/
open Set OneStep Moment
variable {k : ℕ} {a b c m : ℝ} {x y : Box forest}

lemma dot_one (x : Box forest) (a : ℝ) (k : ℕ) :
    dot a (x^(k+1)) oneVec = dot a x (x^k) := by
  have he (i : ℕ) : slotProd (x^(k+1)) oneVec i = slotProd x (x^k) i := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [Pi.pow_apply,oneVec,pow_succ',mul_one]
  simp only [dot,he]

lemma diag_congr (hc : 0 ≤ c) (ha : Tiny a) (hk : 0 < k)
    (hx : x ∈ domain) (hy : y ∈ domain) (he : Same x y) :
    game k c a (S c a) x (x^k) = game k c a (S c a) y (y^k) :=
  tendsto_nhds_unique tendsto_const_nhds
    (star_game_limit hc ha k (fun _ => hx) (fun _ => domain_pow hx k hk) hy (domain_pow hy k hk)
      ((constant_approaches _).same he) ((constant_approaches _).same (he.pow k)))

theorem evaluate (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) (hk : 0<k)
    (hc : c = (↑(k+1:ℕ) : ℝ) * b^2) (z : Directing) :
    game k c a (S c a) (symmetric m z) ((symmetric m z)^k) =
      OneStep.J (Tree.generate z) 0 (k+1) b a m := by
  have hg : 0 ≤ c := by rw [hc]; positivity
  have hs := site_value_at hg ha hm (group_law z k)
  have he := edge_value ha hm (group_law z (k+1))
  have hr : intensity c a = rate (k+1) b a := by rw [intensity,rate,hc,mul_div_assoc]
  rw [sym_power _ _ hk] at hs
  rw [sym_power _ _ (by omega),dot_one] at he
  rw [game,OneStep.J,Nat.add_sub_cancel,grouped_zero hk,grouped_zero (by omega),←hr,
    sub_div,mul_div_assoc _ (edge _ _ _ _),hs,he,hc]
  push_cast
  have := ha.1
  field_simp
  ring

lemma evaluate_same (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) (hk : 0<k)
    (hc : c = (↑(k+1:ℕ) : ℝ) * b^2) (hx : x ∈ domain)
    {z : Directing} (he : Same x (symmetric m z)) :
    game k c a (S c a) x (x^k) =
      OneStep.J (Tree.generate z) 0 (k+1) b a m :=
  (diag_congr (by rw [hc];positivity) ha hk hx (sym_mem hm z) he).trans (evaluate ha hm hk hc z)


end
end OddSpin.Layer
