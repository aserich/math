module
public import UE.JoinDefs

@[expose] public section
namespace UE.Repair
open Real Finset Filter Topology Function
open scoped Classical
noncomputable section
variable {V X : Type} {m k K D n : ℕ}

variable [Fintype V] {i : V} {P Q : UE.Dist V} {a : ℝ}

theorem products (P : UE.Dist V) (f : Fin k → V → ℝ) :
    (iid P k).E (fun y => ∏ j, f j (y j)) = ∏ j, P.E (f j) := by
  change (∑ y : Row V k, (∏ i, P (y i)) * ∏ i, f i (y i)) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin k) (v : V) => P v * f j v)]
  rfl

theorem single_mass (P : UE.Dist V) (i : V) : chance P (fun v => v = i) = P i := by
  simp [chance,Dist.E,mask_def,mul_ite]

theorem iid_joint (Q P : UE.Dist V) (f : V → V → V)
    (hf : ∀ g : V → ℝ, Q.E (fun u => P.E fun v => g (f u v)) = P.E g)
    (g : Config V m → ℝ) :
    (iid Q m).E (fun y => (iid P m).E fun z => g (fun e => f (y e) (z e))) = (iid P m).E g := by
  have one (x : Config V m) :
      (iid Q m).E (fun y => (iid P m).E fun z => mask ((fun e => f (y e) (z e)) = x)) =
      (iid P m) x := by
    simp only [funext_iff,mask_all]
    have he (y : Config V m) := products P (fun e v => mask (f (y e) v = x e))
    simp_rw [he]
    rw [products Q (fun e u => P.E (fun v => mask (f u v = x e)))]
    change _ = ∏ e, P (x e)
    refine prod_congr rfl fun e _ => ?_
    exact (hf (fun v => mask (v = x e))).trans (single_mass _ _)
  have he (z : Config V m) : g z = ∑ x, mask (z = x) * g x := by
    simp [mask_def,ite_mul]
  conv_lhs => arg 2; ext; arg 2; ext; rw [he]
  simp_rw [Dist.sum,Dist.right,one]
  rfl

def skips (P Q : UE.Dist V) (i : V) := ∀ v, P v * mask (v ≠ i) = (1-P i)*Q v

theorem remove (hp : ∀ v, P v ≤ a) (ha : a < 1) (i : V) :
    ∃ Q : UE.Dist V, skips P Q i ∧ (∀ v, Q v ≤ a/(1-a)) := by
  have hi := hp i
  have h := sub_pos.mpr (hi.trans_lt ha)
  let f := fun v => P v * mask (v ≠ i) / (1-P i)
  have hf : ∑ v, f v = 1 := by
    unfold f
    rw [← sum_div]
    change chance P (fun v => ¬v=i) / _ = _
    rw [chance_not,single_mass,div_self h.ne']
  let Q : UE.Dist V := ⟨f,fun v => div_nonneg (mul_nonneg (P.nn _) (mask_nn _)) h.le,hf⟩
  refine ⟨Q,fun v => (mul_div_cancel₀ _ h.ne').symm,fun v => ?_⟩
  exact div_le_div₀ ((P.nn v).trans (hp v)) ((mul_le_of_le_one_right (P.nn v) (mask_le _)).trans (hp _))
    (sub_pos.mpr ha) (sub_le_sub_left hi _)

theorem overlay_E (h : skips P Q i) (g : Table V m k → ℝ) :
    (iid (iid Q k) m).E (fun y => (iid (iid P k) m).E fun z => g (overlay i y z)) =
    (iid (iid P k) m).E g := by
  refine iid_joint _ _ (fun u v => if hit i v then v else u) ?_ g
  intro f
  have ee (b : Row V k → ℝ) :
      (iid P k).E (fun r => mask (¬hit i r) * b r) = (1-P i)^k*(iid Q k).E b := by
    unfold Dist.E
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have h' : (¬hit i r) ↔ ∀ j, r j ≠ i := not_exists
    dsimp only
    rw [h',mask_all,← mul_assoc]
    change ((∏ j, P (r j)) * ∏ j, mask (r j ≠ i))*_ = _*((∏ j, Q (r j))*_)
    rw [← prod_mul_distrib]
    simp only [h _,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  have h1 (u v : Row V k) :
      f (if hit i v then v else u) = f v - mask (¬hit i v)*f v + mask (¬hit i v)*f u := by
    by_cases hh : hit i v <;> simp [mask,hh]
  simp_rw [h1,Dist.add,Dist.sub,ee f,ee (fun _ => _),Dist.const,Dist.left]
  ring

theorem miss_row (h : skips P Q i) (y : Table V m k) (K : ℕ) :
    chance (iid P k) (bad i y K) ≤ k * P i * (chance Q (fun v => ¬Free y K v))^(k-1) := by
  let f := fun (j l : Fin k) (v : V) =>
    if l = j then mask (v = i) else mask (v ≠ i ∧ ¬ Free y K v)
  have he (j : Fin k) : P.E (f j j) = P i := by
    simpa [f,chance] using single_mass P i
  have hh (j l : Fin k) (hl : l ≠ j) :
      P.E (f j l) = (1-P i)*chance Q (fun v => ¬Free y K v) := by
    unfold Dist.E chance
    rw [Dist.E,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [f,hl,↓reduceIte,mask_and,← mul_assoc,h _]
  have h1 (r : Row V k) : mask (bad i y K r) ≤ ∑ j, ∏ l, f j l (r l) := by
    have hn (j : Fin k) (_ : j ∈ univ) : 0 ≤ ∏ l, f j l (r l) :=
      prod_nonneg fun l _ => by unfold f; split <;> exact mask_nn _
    by_cases hr : bad i y K r
    · rw [keep hr]
      obtain ⟨j,hj,hg⟩ := hr
      apply le_trans _ (single_le_sum hn (mem_univ j))
      apply le_of_eq
      symm
      refine prod_eq_one fun l _ => ?_
      by_cases hl : l = j
      · simp [f,hl,keep hj]
      simp only [f,hl,↓reduceIte,keep (hg l hl)]
    rw [drop hr]
    exact sum_nonneg hn
  refine ((iid P k).mono h1).trans ?_
  rw [Dist.sum,mul_assoc]
  refine le_trans (sum_le_sum (g := fun _ => P i * (chance Q (fun v => ¬ Free y K v))^(k-1)) ?_)
    (by simp)
  intro j _
  rw [products P (f j),← mul_prod_erase _ _ (mem_univ j),he]
  refine mul_le_mul_of_nonneg_left ?_ (P.nn _)
  rw [prod_congr (s₂ := univ.erase j) rfl (fun l hl => hh j l (mem_erase.mp hl).1), prod_const]
  rw [show (univ.erase j).card = k-1 by simp]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (P.le i)) (chance_nn _ _))
    (mul_le_of_le_one_left (chance_nn _ _) (sub_le_self _ (P.nn i))) _

theorem avoids (h : skips P Q i) (hp : P i < 1) (y : Table V m k)
    (hy : 0 < iid (iid Q k) m y) : ∀ e j, y e j ≠ i := by
  intro e j he
  have hi : Q i = 0 := by
    have hu := h i
    rw [drop (by simp : ¬ i ≠ i),mul_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (sub_pos.mpr hp).ne'
  apply hy.ne'
  exact prod_eq_zero (mem_univ e) (prod_eq_zero (mem_univ j) (by rw [he,hi]))

end
end UE.Repair
