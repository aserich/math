module
public import Bethe.LookCut

@[expose] public section
namespace Bethe.Plan
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

open Bethe.Tree
variable (B : Plan) (ha : 0 < a)

def fence (T : Tree) (d : ℕ) (ha : 0 < a) : T.Decision := (B.use T ha).shield d

theorem fence_bound (hW : T.Bounded W) (d : ℕ) :
    (B.fence T d ha).BoundPay (d*edgeBound W a) :=
  Decision.shield_bound hW d ha (fun x i _ => B.use_pay ha hW x i)

theorem fence_prob (T : Tree) (d : ℕ) (x : T.V × Ω) (i : ℕ) :
    ∀ᶠ n in atTop, (B.fence (T.cut n) d ha).p x i = (B.fence T d ha).p x i := by
  filter_upwards [B.D.view_eventually T B.r x i,T.keep_eventually x.1 i] with m he ht
  have hh : (T.cut m).keep d x.1 i ↔ T.keep d x.1 i :=
    and_congr (Iff.of_eq (congrArg (· ≤ d) ht.1)) (Iff.of_eq (congrArg (· ≤ d) ht.2))
  simp only [fence,Decision.shield,use,prob,hh,he]
  rfl

theorem fence_stable (T : Tree) (d : ℕ) :
    (B.fence T d ha).reduced.stable (fun n => (B.fence (T.cut n) d ha).chopped) := by
  refine Eventually.of_forall fun x => ?_
  filter_upwards [T.cut_eventual x.1,
    (eventually_all_finset (T.ports x.1)).mpr (fun i _ => B.fence_prob ha T d x i)]
    with n hn he
  change ((T.cut n).ports x.1).filter ((B.fence (T.cut n) d ha).kept x) =
    (T.ports x.1).filter ((B.fence T d ha).kept x)
  erw [hn]
  exact filter_congr (fun i hi => iff_of_eq (congrArg (T.toss x i ≤ ·) (he i hi)))

theorem fence_star (T : Tree) (d : ℕ) (x : T.V × Ω) :
    ∀ᶠ n in atTop, (T.cut n).seeds.star (B.fence (T.cut n) d ha).pay x =
      T.seeds.star (B.fence T d ha).pay x := by
  filter_upwards [T.cut_eventual x.1,
    (eventually_all_finset (T.ports x.1)).mpr (fun i _ => B.fence_prob ha T d x i)]
    with n hn he
  exact sum_congr hn (fun i hi => congrArg (reward (T.w x.1 i)) (he i hi))

theorem fence_limit (hc : 0 < c) (hW : T.Bounded W) (d k : ℕ) :
    Tendsto (fun n => (B.fence (T.cut n) d ha).short c k) atTop
      (𝓝 ((B.fence T d ha).short c k)) := by
  have hb (n) := B.fence_bound ha (T.cut_bounded hW n) d
  refine tendsto_integral_of_dominated_convergence (μ:=T.seeds.μ)
    (F:=fun n => (B.fence (T.cut n) d ha).returns c k) (fun _ => W + log (1+c) + d*edgeBound W a/2)
    (fun n => ((B.fence (T.cut n) d ha).returns_int hc (T.cut_bounded hW n)
      (hb n).int k).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (hb n).bound hc (T.cut_bounded hW n) k x
  filter_upwards [Reduced.fixed_bonus (B.fence_stable ha T d) c k] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx,B.fence_star ha T d x] with n he hn
  change (B.fence (T.cut n) d ha).opened.localBonus c k x =
    (B.fence T d ha).opened.localBonus c k x at he
  exact congrArg₂ (· + ·) (congrArg (T.b x.1 + ·) he.symm) (congrArg (· / 2) hn.symm)

theorem fence_upper (hc : 0 < c) (hW : T.Bounded W) (d : ℕ) (hk : 0 < k) :
    (B.fence T d ha).short c k ≤ T.bethe c := by
  refine le_of_tendsto_of_tendsto (B.fence_limit ha hc hW d k) (bethe_cut hc hW)
    (Eventually.of_forall fun n => ?_)
  have hl : (B.fence (T.cut n) d ha).Local := ⟨_,(B.use_reads _ ha).shield d⟩
  exact hl.bounded_upper hc (T.cut_bounded hW n) (T.cut_cap n)
    (B.fence_bound ha (T.cut_bounded hW n) d).int hk

end
end Bethe.Plan
