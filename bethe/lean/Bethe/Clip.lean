module
public import Bethe.Follow

@[expose] public section
namespace Bethe.Tree.Decision
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {F : T.Decision} {U : ℕ → T.Decision} {L : ℝ}

def clip (F : T.Decision) (ha : 0 < a) : T.Decision where
  p x i := if T.w x.1 i < a then 0 else F.p x i
  unit x i := by split; exact ⟨le_rfl,zero_le_one⟩;exact F.unit _ _
  zero x i he := by rw [he,ite_eq_left ha]
  meas i := Measurable.ite (measurableSet_lt ((T.mw i).comp measurable_fst) measurable_const)
    measurable_const (F.meas i)
  symm x i hi := by
    change (if T.w (T.move x.1 i) (T.back x.1 i) < a then 0 else
        F.p (T.hop x i) (T.back x.1 i)) = _
    rw [show T.w _ _ = _ from T.same _ _ hi,F.symm x i hi]

theorem clip_le (F : T.Decision) (ha : 0 < a) (x : T.V × Ω) (i : ℕ) :
    (F.clip ha).p x i ≤ F.p x i := by
  dsimp only [clip]
  split
  · exact (F.unit _ _).1
  exact le_rfl

theorem clip_pay (F : T.Decision) (ha : 0 < a) (x : T.V × Ω) (i : ℕ) :
    F.pay x i ≤ (F.clip ha).pay x i + a := by
  by_cases he : T.w x.1 i < a
  · have hh := F.pay_le x i
    conv_rhs => rw [pay]
    rw [show (F.clip ha).p x i = 0 from ite_eq_left he,reward_zero]
    linarith only [log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (T.hw x.1 i)),he,hh]
  exact le_add_of_nonneg_right ha.le |>.trans_eq (by
    simp only [pay,clip,ite_eq_right he])

theorem star_limit (hW : T.Bounded W) (hd : T.Cap d) (_ha : 0 < a)
    (hg : ∀ x, ∀ i ∈ T.ports x.1, |F.pay x i| ≤ edgeBound W a) :
    F.BoundPay (d*edgeBound W a) :=
  fun x => (T.seeds.star_bound (f:=F.pay) (v:=x) (hg x)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd x.1)) (edgeBound_nn hW.1 _))

theorem clip_bound (F : T.Decision) (hW : T.Bounded W) (hd : T.Cap d) (ha : 0 < a) :
    (F.clip ha).BoundPay (d*edgeBound W a) :=
  star_limit hW hd ha fun x i _ => reward_cut_bound ha (T.hw x.1 i) (hW.2.2 x.1 i) (F.unit x i)

theorem clip_loss (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hf : F.finiteScore)
    (ha : 0 < a) (k : ℕ) : F.short c k ≤ (F.clip ha).short c k + d*a/2 := by
  refine compare_int (μ:=T.seeds.μ) (F.returns_int hc hW hf k)
    ((F.clip ha).returns_int hc hW (F.clip_bound hW hd ha).int k) ?_
  intro x
  have hh := Mask.bonus_le (T:=T.seeds) (D:=(F.clip ha).mask) (E:=F.mask)
    (fun y i _ h => le_trans h (F.clip_le ha y i)) hc k x
  have hs := add_edge_error (T:=T.seeds) (f:=F.pay) (g:=(F.clip ha).pay)
    (d:=d) (fun u => hd u.1) ha.le x (fun i _ => F.clip_pay ha x i)
  unfold returns
  linarith! only [hh,hs]

theorem Local.clip_upper (h : F.Local) (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (ha : 0 < a) (hk : 0 < k) : (F.clip ha).short c k ≤ T.bethe c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨B,_,he⟩ := hr.approx
  have ht : (F.clip ha).Follows (fun n => (B n).use T ha) := by
    filter_upwards [he] with x hx i hi
    dsimp only [clip,Plan.use]
    by_cases hw : T.w x.1 i < a
    · simp only [ite_eq_left hw]
      exact Above.const _
    simp only [ite_eq_right hw]
    exact hx _ hi
  have hb (n) : ((B n).use T ha).BoundPay (d*edgeBound W a) :=
    star_limit hW hd ha (fun x i _ => (B n).use_pay ha hW x i)
  exact le_of_tendsto (ht.short hc hW hb k)
    (Eventually.of_forall fun n => (B n).use_upper ha hc hW hd hk)

theorem Local.bounded_upper (h : F.Local) (hc : 0 < c) (hW : T.Bounded W)
    (hd : T.Cap d) (hf : F.finiteScore) (hk : 0 < k) : F.short c k ≤ T.bethe c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a := ε/((d:ℝ)+1)
  have ha : 0 < a := by unfold a;positivity
  have he : ((d:ℝ)+1)*a = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [he,ha,hε,h.clip_upper hc hW hd ha hk,clip_loss hc hW hd hf ha k]

end
end Bethe.Tree.Decision
