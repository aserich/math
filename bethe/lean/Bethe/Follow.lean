module
public import Bethe.Stabilize

@[expose] public section
namespace Bethe.Tree.Decision
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {F : T.Decision} {U : ℕ → T.Decision} {L : ℝ}

def Follows (F : T.Decision) (U : ℕ → T.Decision) :=
  ∀ᵐ x ∂T.seeds.μ, ∀ i ∈ T.ports x.1, Above (fun n => (U n).p x i) (F.p x i)

theorem Follows.stable (h : F.Follows U) :
    F.reduced.stable (fun n => (U n).reduced) := by
  filter_upwards [h] with x hx
  have he : ∀ i ∈ T.ports x.1, ∀ᶠ n in atTop, (U n).kept x i ↔ F.kept x i :=
    fun i hi => (hx i hi).opened (T.toss x i)
  filter_upwards [(eventually_all_finset _).mpr he] with n hn
  exact filter_congr hn

theorem Follows.pay (h : F.Follows U) :
    ∀ᵐ x ∂T.seeds.μ, Tendsto (fun n => T.seeds.star (U n).pay x) atTop
      (𝓝 (T.seeds.star F.pay x)) := by
  filter_upwards [h] with x hx
  refine tendsto_finsetSum (T.ports x.1) fun i hi => ?_
  have he := (hx i hi).1
  have ht := continuous_negMulLog
  exact (((ht.tendsto _ |>.comp he).add ((ht.tendsto _).comp
    (he.const_sub 1))).add (he.mul_const (log (T.w x.1 i)))).sub_const _

def BoundPay (F : T.Decision) (L : ℝ) :=
  ∀ x, |T.seeds.star F.pay x| ≤ L

theorem BoundPay.int (h : F.BoundPay L) : F.finiteScore :=
  int_bound (T.seeds.mstar F.mpay) h

theorem BoundPay.bound (h : F.BoundPay L) (hc : 0 < c) (hW : T.Bounded W)
    (k : ℕ) (x : T.V × Ω) :
    |F.returns c k x| ≤ W + log (1+c) + L/2 := by
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ?_ (bonus_abs (T:=F.opened) hc k x))) ?_)
  · rw [abs_of_nonneg (T.hb _)]
    exact hW.2.1 _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h x) (by norm_num)

theorem Follows.short (h : F.Follows U) (hc : 0 < c) (hW : T.Bounded W)
    (hb : ∀ n, (U n).BoundPay L) (k : ℕ) :
    Tendsto (fun n => (U n).short c k) atTop (𝓝 (F.short c k)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=T.seeds.μ)
    (F:=fun n => (U n).returns c k) (fun _ => W + log (1+c) + L/2)
    (fun n => ((U n).returns_int hc hW (hb n).int k).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (hb n).bound hc hW k x
  filter_upwards [Reduced.fixed_bonus h.stable c k,h.pay] with x hx he
  have hh : Tendsto (fun n => (U n).opened.localBonus c k x) atTop
      (𝓝 (F.opened.localBonus c k x)) :=
    tendsto_const_nhds.congr' (hx.mono fun _ e => e.symm)
  exact (hh.const_add _).add (he.div_const _)

theorem pay_le (F : T.Decision) (x : T.V × Ω) (i : ℕ) : F.pay x i ≤ 0 := by
  rcases (T.hw x.1 i).eq_or_lt with he|hp
  · rw [Decision.pay,F.zero _ _ he.symm,← he,reward_zero]
    simp
  exact reward_le (F.unit _ _) hp

end
end Bethe.Tree.Decision
