module
public import ModuleSAT.Fortify

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

theorem supported_hint [NeZero n] {L : Kernel G n} (h : 0 < hints G n d L) :
    ∃ j ≤ d, ∃ v : Fin j → Fin n, L = hold G v := by
  change 0 < (uni (d+1)).E (fun i => pins n G i.val L) at h
  by_contra! hh
  have he : (uni (d+1)).E (fun i => pins n G i.val L) = 0 := by
    refine (Dist.eq _ (g := fun _ => 0) ?_).trans (Dist.const _ _)
    intro i
    apply le_antisymm _ (Dist.nn _ _)
    apply le_of_not_gt
    rw [pins_raw,image_pos]
    rintro ⟨v,_,hv⟩
    exact hh i (Nat.le_of_lt_succ i.isLt) v hv.symm
  exact h.ne' he

theorem fresh_bound [NeZero n] (hs : surplus p q k ε c) (m l d : ℕ) :
    success (iid p k) q n (m+l) ≤
      chance (paired (iid p k) n m d)
        (fun z => ¬frequent p (targets p q k) ε (survey z)) +
      exp (d * log (Nat.card G) - l*c) := by
  let w := iid p k
  let P := paired w n m d
  rw [extend_eq,← paired_first _ d,chance]
  refine le_trans (on_pos P ?_) ((P.add _ (fun _ => exp (d * log (Nat.card G) - l*c))).trans
    (congrArg (_ + ·) (P.const _))).le
  intro z hz
  by_cases hf : frequent p (targets p q k) ε (survey z)
  · rw [drop (not_not.mpr hf),zero_add]
    change 0 < (draws w n m).prod (hints G n d) z at hz
    rw [Dist.prod_apply] at hz
    obtain ⟨j,hj,v,hv⟩ := supported_hint (pos_of_mul_pos_right hz (Dist.nn _ _))
    simp only [survey,hv] at hf
    refine le_trans (Dist.mono _ fun b => record_bound hs hf b l) ?_
    rw [Dist.const]
    exact Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (group_nn _)) le_rfl)
  rw [keep hf]
  exact le_add_of_le_of_nonneg ((Dist.mono _ fun _ =>
    chance_le _ _).trans_eq (Dist.const _ _)) (Real.exp_pos _).le

theorem fresh_vanish (h : Density M s) (h' : Density N t) (ht : s < t)
    (hd : Thin D) (a : ℝ) (hc : 0 < c) :
    Vanishes (fun n => exp ((D n:ℝ) * a - ((N n - M n:ℕ):ℝ)*c)) := by
  apply Real.tendsto_exp_atBot.comp
  have hl := ((show Tendsto _ _ _ from hd.sparse).mul_const a).sub
    (((show Tendsto _ _ _ from h').sub (show Tendsto _ _ _ from h)).mul_const c)
  have he : 0 * a - (t-s)*c < 0 := by rw [zero_mul];exact sub_neg.mpr (mul_pos (sub_pos.mpr ht) hc)
  apply (tendsto_natCast_atTop_atTop.atTop_mul_neg he hl).congr'
  filter_upwards [h.before h' ht,eventually_gt_atTop 0] with n hn hn'
  rw [Nat.cast_sub hn.le]
  field_simp

theorem unsolvable (p : Dist (G →+ F)) (q : Dist F) (hk : 3 ≤ k)
    (h : Density M s) (h' : Density N t) (hs : 0 < s) (ht : s < t)
    (hp : ∀ z, 0 < pressure (iid p k) (targets p q k z) s) :
    Vanishes (fun n => success (iid p k) q (n+1) (N n)) := by
  have ha := abundant p hk h hs span_thin hp
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (chance_nn _ _),?_⟩
  intro ε he
  obtain ⟨η,hu,hη⟩ := ((ha _ (half_pos he)).and small_pos).exists
  obtain ⟨c,hc,hc'⟩ := surplus_exists p q k hη
  have hv := fresh_vanish h h' ht span_thin (log (Nat.card G)) hc
  filter_upwards [hu,(show Tendsto _ _ _ from hv).eventually_lt_const (half_pos he),h.before h' ht]
    with n hn hm ht'
  have hb := fresh_bound (n := n+1) hc' (M n) (N n-M n) (spanAt n)
  rw [Nat.add_sub_of_le ht'.le] at hb
  exact hb.trans_lt ((add_lt_add hn hm).trans_eq (add_halves ε))

end
end ModuleSAT

