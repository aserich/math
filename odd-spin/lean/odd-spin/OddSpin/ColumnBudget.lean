module
public import OddSpin.SplitCredit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Summing the cost of a branch through all levels -/

open Set
variable {T U : Shape} {n i : ℕ} {ms : List ℝ} {m u : ℝ} {S B : Team}

def balance (n : ℕ) (x : Spin ms) (T : Shape) (S : Team) :=
  n * ∑ i ∈ S, credit x T S i

lemma balance_bd (x : Spin ms) (hs : smallSet n S) (T : Shape) :
    balance n x T S ≤ (n:ℝ)^3 := by
  have h : (S.card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card
      (show S ⊆ Finset.range n from fun _ hi => Finset.mem_range.mpr (hs _ hi))).trans_eq
        (Finset.card_range n)
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=S) (fun i _ => credit_le x T S i)) (Nat.cast_nonneg (α:=ℝ) n)).trans
  rw [Finset.sum_const,nsmul_eq_mul,show (n:ℝ)^3=n*(n*(n:ℝ)) by ring]
  gcongr

lemma vary_part (x : Spin (m::ms)) (h : Valid n T) (hm : Levels m ms)
    (hs : smallSet n B) :
    |readout x T B - (kids x).avg (fun y => readout y T B)| +
    (kids x).avg (fun y => balance n y T B) ≤ balance n x T B := by
  let P := parts T m B
  let r (A : Team) (y : Spin ms) := readout y T A
  let v A := variance (kids x) (r A)
  have cp := covers h hm.le hs
  have hv : (∑ A ∈ P, v A) ≤ ∑ i ∈ B, v (cell T m B i) := by
    rw [←cp.sum]
    refine Finset.sum_le_sum fun A ha => ?_
    obtain ⟨i,hi⟩ := cp.ne _ ha
    have he := (part_iff h hm.le hs (cp.sub _ ha hi)).mp ⟨ha,hi⟩
    apply le_trans (le_of_eq (congrArg v he))
    exact Finset.single_le_sum (f:=fun i => v (cell T m B i)) (fun _ _ => var_nn ..) hi
  have hc : P.card ≤ n :=
    Finset.card_image_le.trans ((Finset.card_le_card
      (show B ⊆ Finset.range n from fun _ hi => Finset.mem_range.mpr (hs _ hi))).trans_eq
        (Finset.card_range n))
  have hj := jump_le (kids x) (S:=P) r (fun A _ y => read_bd y T A)
  have hb : |readout x T B - (kids x).avg (fun y => readout y T B)| ≤
      n * ∑ i ∈ B, v (cell T m B i) := by
    rw [abs_sub_comm]
    simp only [P,r,split_readout _ h hm hs] at hj
    exact hj.trans (mul_le_mul (Nat.cast_le.mpr hc) hv
      (Finset.sum_nonneg fun _ _ => var_nn ..) (by positivity))
  apply (add_le_add_left hb _).trans
  simp only [balance,Law.scale,avg_sum,←mul_add,←Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i hi => ?_
  have g : (kids x).avg (fun y => credit y T B i) ≤
    (kids x).avg (fun y => ((cell T m B i).card:ℝ)-(readout y T (cell T m B i))^2) :=
    Law.mono (kids x) fun j => pass_credit ((kids x).val j) h hm hs hi
  rw [Law.sub,Law.const] at g
  rw [credit]
  simp only [v,variance_eq,r]
  linarith

def jumpCost (x : Spin (m::ms)) (T U : Shape) (S : Team) :=
  |readout x T S - ∏ B ∈ parts U m S, (kids x).avg (fun y => readout y T B)|

lemma jump_budget (x : Spin (m::ms)) (h : Valid n T) (g : Valid n U) (le : T ≤ U)
    (hm : Levels m ms) (hs : smallSet n S) :
    jumpCost x T U S + (∑ B ∈ parts U m S, (kids x).avg (fun y => balance n y T B))
      ≤ balance n x T S := by
  have cp := covers g hm.le hs
  rw [jumpCost,read_across x h g le hm.le hs]
  have h₀ := product_gap (S:=parts U m S) (fun A _ => read_bd x T A)
    (fun A _ => avg_le (kids x) fun y => read_bd y T A)
  refine (add_le_add_left h₀ _).trans ?_
  rw [←Finset.sum_add_distrib]
  apply le_trans (Finset.sum_le_sum (fun B hb =>
    vary_part x h hm (hs.sub (part_sub hb))))
  unfold balance
  rw [←Finset.mul_sum,←cp.sum (credit x T S)]
  apply le_of_eq
  refine congrArg _ (Finset.sum_congr rfl fun B hb => Finset.sum_congr rfl fun i hi => ?_)
  simp only [credit,finer_cell h g le hb hi]


end
end OddSpin.Layer
