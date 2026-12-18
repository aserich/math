module
public import Incidence.BaseMatrix

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


/- Exact arithmetic. A list is used only for the evaluation order. -/
def Q : ℕ := 1000000000000000
def readQ (n : ℕ) : ℝ := n / (Q : ℝ)
def point (x : V) : Point := fun i => readQ (x i)
def Valid (x : V) : Prop := ∀ i, x i ≤ Q
def product (I : List Edge) (x : V) := (I.map x).prod
def comp (x : V) : V := fun i => Q - x i
def output (e : ℕ) (a : Fin 5) := if a = 1 then Q else e

theorem denom : 0 < (Q : ℝ) := by unfold Q; norm_num
theorem denomN : 0 < Q := by decide
theorem first : readQ Q = 1 := div_self denom.ne'
theorem read_le {a b} : readQ a ≤ readQ b ↔ a ≤ b := by
  rw [readQ,readQ,div_le_div_iff_of_pos_right denom,Nat.cast_le]
theorem read_mem {a} (h : a ≤ Q) : readQ a ∈ Pr :=
  ⟨div_nonneg (Nat.cast_nonneg _) denom.le, (read_le.mpr h).trans_eq first⟩
theorem point_mem {x} (h : Valid x) : point x ∈ Cube 15 :=
  (cube_iff _).mpr fun i => read_mem (h i)
theorem complement_read {a} (h : a ≤ Q) : readQ (Q-a) = 1 - readQ a := by
  simp only [readQ,Nat.cast_sub h,sub_div,div_self denom.ne']
theorem output_read (e : ℕ) (a) : readQ (output e a) = noise (readQ e) a := by
  unfold output noise
  split
  · exact first
  rfl

theorem erase_eq {I : List Edge} (h : I.Nodup) (i : Edge) :
    (I.erase i).toFinset = I.toFinset.erase i := by
  ext j
  simp [h.mem_erase_iff]
theorem product_read {I : List Edge} (h : I.Nodup) (x : V) :
    (product I x : ℝ) / (Q : ℝ)^I.length = ∏ i ∈ I.toFinset, point x i := by
  simp only [point,readQ,prod_div_distrib,prod_const,List.toFinset_card_of_nodup h]
  simp only [List.prod_toFinset _ h,product,Nat.cast_list_prod,List.map_map,Function.comp_def]
theorem read_success {I : List Edge} (h : I.Nodup) {x : V} (hx : Valid x) :
    (product I (comp x) : ℝ) / (Q : ℝ)^I.length = success I.toFinset (point x) := by
  rw [product_read h,success]
  exact prod_congr rfl fun i _ => complement_read (hx i)

/-- The last argument of roundQ is the number of powers of Q to remove. -/
def roundQ (up : Bool) (a j : ℕ) :=
  if up then min Q ((a + Q^j - 1) / Q^j) else min Q (a / Q^j)

theorem round_le (u : Bool) (a j) : roundQ u a j ≤ Q := by
  unfold roundQ
  split <;> exact min_le_left _ _

theorem round_down (a j) :
    readQ (roundQ false a j) ≤ (a:ℝ) / (Q:ℝ)^(j+1) := by
  rw [pow_succ,← div_div,readQ,div_le_div_iff_of_pos_right denom,
    le_div_iff₀ (pow_pos denom j)]
  norm_cast
  exact le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) (Nat.div_mul_le_self _ _)

theorem round_up {a : ℕ} {j} (h : (a:ℝ) / (Q:ℝ)^(j+1) ≤ 1) :
    (a:ℝ) / (Q:ℝ)^(j+1) ≤ readQ (roundQ true a j) := by
  rw [show roundQ true a j = min Q ((a + Q^j - 1) / Q^j) from rfl,readQ,Nat.cast_min, ← min_div_div_right denom.le,
    div_self denom.ne',le_min_iff]
  refine ⟨h,?_⟩
  rw [pow_succ,← div_div,div_le_div_iff_of_pos_right denom,
    div_le_iff₀ (pow_pos denom j)]
  norm_cast
  have ha := Nat.lt_mul_div_succ (a + Q^j - 1) (pow_pos denomN j)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm] at ha
  omega

end Codes.BEC.AR4JA
