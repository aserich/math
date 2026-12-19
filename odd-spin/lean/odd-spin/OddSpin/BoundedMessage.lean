module

public import OddSpin.Assembly

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
Legality of the outgoing mark with a common deterministic envelope.
The certificate produces a hierarchy on the bounded interval itself.
-/

variable {ms : List ℝ} {p : ℕ}

lemma bits_total (x : Inputs p) :
    (∑ t : Pattern p, ∏ i, prob (x i) (t i)) = 1 := by
  rw [← Fintype.prod_sum (fun i b => prob (x i) b)]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  simp only [prob,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma extend_bounds {W : Table p} {r : ℝ} (h : ∀ t, r ≤ W t ∧ W t ≤ 1) (x : Inputs p) :
    r ≤ extend W x ∧ extend W x ≤ 1 := by
  have hn (t : Pattern p) : 0 ≤ ∏ i, prob (x i) (t i) :=
    Finset.prod_nonneg (fun _ _ => prob_nonneg _ _)
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_right (h t).1 (hn t))
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_right (h t).2 (hn t))
  rw [← Finset.mul_sum,bits_total,mul_one] at hl
  simp only [one_mul,bits_total] at hu
  exact ⟨hl,hu⟩

theorem pointwise_bound {W : Table p} {r : ℝ} (hr : 0 < r)
    (h : ∀ t, r ≤ W t ∧ W t ≤ 1) (i : Fin p) (x : Inputs p) :
    |spinMean (other W (fun t => hr.trans_le (h t).1) i x)| ≤ (1-r)/(1+r) := by
  let w := other W (fun t => hr.trans_le (h t).1) i x
  have up : r ≤ w.up ∧ w.up ≤ 1 := by
    have hu := extend_bounds h (Function.update x i (⟨1,by norm_num⟩ : BitMean))
    rw [split_slot W (fun t => hr.trans_le (h t).1)] at hu
    change r ≤ column w 1 ∧ column w 1 ≤ 1 at hu
    rwa [show column w 1 = w.up by unfold column;ring] at hu
  have dn : r ≤ w.dn ∧ w.dn ≤ 1 := by
    have hd := extend_bounds h (Function.update x i (⟨-1,by norm_num⟩ : BitMean))
    rw [split_slot W (fun t => hr.trans_le (h t).1)] at hd
    change r ≤ column w (-1) ∧ column w (-1) ≤ 1 at hd
    rwa [show column w (-1) = w.dn by unfold column;ring] at hd
  change |spinMean w| ≤ _
  apply message_bound
  · field_simp
    nlinarith [up.2,dn.1]
  · field_simp
    nlinarith [dn.2,up.1]

theorem push_comp {X Y Z : Type} (ms : List ℝ) (g : Y → Z) (f : X → Y) (x : Tree X ms) :
    push ms g (push ms f x) = push ms (fun a => g (f a)) x := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [push,push,push]
    apply Law.eq (Law.canon_map ..) (Law.canon_map ..)
    intro h
    simp only [Law.map_avg,ih]

theorem push_tilt {X Y : Type} {ms : List ℝ} (f : X → Y) (F : Y → ℝ)
    (x : Tree X ms) :
    changed ms F (push ms f x) =
      push ms f (changed ms (fun a => F (f a)) x) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Law (Tree X ms) at x
    rw [push,changed,changed,push]
    apply Law.eq (Law.canon_map ..) (Law.canon_map ..)
    intro h
    simp only [Law.map_avg,nodeTilt,Law.tilt_avg,value_push,ih]

def Realized (a : ℝ) (y : Bundle ms ℝ) :=
  ∃ z : Bundle ms {v : ℝ // |v| ≤ a}, y = liftMap Subtype.val z

theorem outgoing_legal {W : Table p} {r : ℝ} (hr : 0 < r)
    (h : ∀ t, r ≤ W t ∧ W t ≤ 1) (i : Fin p) (x : Bundle ms (Inputs p)) :
    Realized ((1-r)/(1+r)) (outgoing W (fun t => hr.trans_le (h t).1) i x) := by
  let g := other W (fun t => hr.trans_le (h t).1) i
  let b := fun a => (⟨spinMean (g a),pointwise_bound hr h i a⟩ : {v : ℝ // |v| ≤ (1-r)/(1+r)})
  let res := fun y => push ms b (changed ms (fun a => logMass (g a)) y)
  refine ⟨x.map res,?_⟩
  apply Law.eq (Law.canon_map ..) (Law.canon_map ..)
  intro k
  simp only [liftMap,Law.map_avg,message,push_tilt,push_comp,res,b,g]

theorem signed_table_admissible (ho : ordered ms) {W : Table p} {r : ℝ}
    (hr : 0 < r) (h : ∀ t, r ≤ W t ∧ W t ≤ 1) (x q : Trials ms p) :
    ∃ y : Fin p → Bundle ms ℝ,
      (∀ i, Realized ((1-r)/(1+r)) (y i)) ∧
      energy W x - energy W q = ∑ i, (cost ms (y i) (x i) - cost ms (y i) (q i)) :=
  ⟨legal W (fun t => hr.trans_le (h t).1) x q,
    fun i => outgoing_legal hr h i (others x q i),
    signed_table_secant ho W (fun t => hr.trans_le (h t).1) x q⟩

end
end OddSpin.Boolean
