module
public import Bethe.Fence

@[expose] public section
namespace Bethe.Tree.Decision
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {F : T.Decision} {U : ℕ → T.Decision} {L : ℝ}

theorem Local.fence_upper (h : F.Local) (hc : 0 < c) (hW : T.Bounded W)
    (d : ℕ) (ha : 0 < a) (hk : 0 < k) : ((F.clip ha).shield d).short c k ≤ T.bethe c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨B,_,he⟩ := hr.approx
  have ht : ((F.clip ha).shield d).Follows (fun n => (B n).fence T d ha) := by
    filter_upwards [he] with x hx i hi
    dsimp only [clip,Plan.use,Plan.fence,shield]
    by_cases hd : T.keep d x.1 i
    · simp only [ite_eq_left hd]
      by_cases hw : T.w x.1 i < a
      · simp only [ite_eq_left hw]
        exact Above.const _
      simp only [ite_eq_right hw]
      exact hx _ hi
    simp only [ite_eq_right hd]
    exact Above.const _
  exact le_of_tendsto (ht.short hc hW (fun n => (B n).fence_bound ha hW d) k)
    (Eventually.of_forall fun n => (B n).fence_upper ha hc hW d hk)

theorem shield_loss (F : T.Decision) (d : ℕ) (ha : 0 < a) (x : T.V × Ω) :
    T.seeds.star F.pay x ≤ T.seeds.star ((F.clip ha).shield d).pay x + d*a := by
  have hh : T.seeds.star F.pay x ≤ T.seeds.star (F.shield d).pay x := by
    refine sum_le_sum fun i _ => ?_
    rw [shield_pay]
    split
    · exact le_rfl
    exact F.pay_le x i
  rw [F.shield_star] at hh
  rw [shield_star]
  refine hh.trans (add_edge_error (T:=(T.cut d).seeds) (d:=d)
    (fun u => T.cut_cap d u.1) ha.le x (fun i _ => F.clip_pay ha x i))

theorem shield_bonus (F : T.Decision) (hc : 0 < c) (d : ℕ) (ha : 0 < a)
    (k : ℕ) (x : T.V × Ω) :
    (F.shield d).opened.localBonus c k x ≤ ((F.clip ha).shield d).opened.localBonus c k x := by
  refine Mask.bonus_le (T:=T.seeds) (D:=((F.clip ha).shield d).mask)
    (E:=(F.shield d).mask) ?_ hc k x
  intro y i _ h
  refine le_trans (show T.toss y i ≤ ((F.clip ha).shield d).p y i from h)
    (show ((F.clip ha).shield d).p y i ≤ (F.shield d).p y i from ?_)
  dsimp only [shield]
  split
  · exact F.clip_le ha _ _
  exact le_rfl

theorem shield_stable (F : T.Decision) : F.reduced.stable (fun d => (F.shield d).reduced) := by
  refine Eventually.of_forall fun x => ?_
  filter_upwards [T.cut_eventual x.1] with d hd
  refine filter_congr (fun i hi => ?_)
  have hh : T.keep d x.1 i := (T.mem_cut.mp (show i ∈ (T.cut d).ports x.1 by rw [hd];exact hi)).2
  change (F.shield d).kept x i ↔ F.kept x i
  simp only [kept,shield,ite_eq_left hh]

def partialScore (F : T.Decision) (c : ℝ) (k d : ℕ) (x : T.V × Ω) :=
  T.b x.1 + (F.shield d).opened.localBonus c k x + T.seeds.star F.pay x / 2

theorem partial_int (hf : F.finiteScore) (hc : 0 < c) (hW : T.Bounded W) (k d : ℕ) :
    Integrable (F.partialScore c k d) T.seeds.μ :=
  ((fields_int hW.seeds).add (bonus_int (T:=(F.shield d).opened) hc k)).add
    (Integrable.div_const hf 2)

theorem Local.partial_upper (h : F.Local) (hc : 0 < c) (hW : T.Bounded W)
    (hf : F.finiteScore) (d : ℕ) (hk : 0 < k) :
    (∫ x, F.partialScore c k d x ∂T.seeds.μ) ≤ T.bethe c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a := ε/((d:ℝ)+1)
  have ha : 0 < a := by unfold a;positivity
  have he : ((d:ℝ)+1)*a = ε := mul_div_cancel₀ _ (by positivity)
  have hb : ((F.clip ha).shield d).BoundPay (d*edgeBound W a) :=
    shield_bound hW d ha (fun x i _ =>
      reward_cut_bound ha (T.hw x.1 i) (hW.2.2 x.1 i) (F.unit x i))
  refine le_trans ?_ (add_le_add (h.fence_upper hc hW d ha hk) le_rfl)
  refine compare_int (μ:=T.seeds.μ) (partial_int hf hc hW k d)
    (returns_int _ hc hW hb.int k) ?_
  intro x
  unfold partialScore returns
  linarith! only [F.shield_bonus hc d ha k x,F.shield_loss d ha x,ha,hε,he]

theorem partial_limit (hf : F.finiteScore) (hc : 0 < c) (hW : T.Bounded W) (k : ℕ) :
    Tendsto (fun d => ∫ x, F.partialScore c k d x ∂T.seeds.μ) atTop (𝓝 (F.short c k)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=T.seeds.μ)
    (F:=F.partialScore c k) (fun x => W + log (1+c) + |T.seeds.star F.pay x|/2)
    (fun d => (partial_int hf hc hW k d).aestronglyMeasurable)
    ((integrable_const _).add ((Integrable.abs hf).div_const _))
    (fun d => Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add ?_ (bonus_abs (T:=(F.shield d).opened) hc k x))) ?_)
    · rw [abs_of_nonneg (T.hb _)]
      exact hW.2.1 _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  filter_upwards [Reduced.fixed_bonus F.shield_stable c k] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx] with n he
  exact congrArg (fun z => T.b x.1 + z + T.seeds.star F.pay x / 2) he.symm

theorem Local.upper (h : F.Local) (hc : 0 < c) (hW : T.Bounded W)
    (hf : F.finiteScore) : F.value c ≤ T.bethe c :=
  F.by_short hc hW hf fun k hk =>
    le_of_tendsto (partial_limit hf hc hW k)
      (Eventually.of_forall fun d => h.partial_upper hc hW hf d hk)

end
end Bethe.Tree.Decision
