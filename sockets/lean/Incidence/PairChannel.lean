module
public import Incidence.ErasureFormula
public import OnePool.Shannon

@[expose] public section
open Real Finset Filter Topology MeasureTheory Sockets Selection OnePool
noncomputable section
namespace Codes.Cosets


def asymmetric (x : Bool) : Bias := if x then fair else atom false
def pair (s x : Bool) : Selection.Dist (Bool × Bool) :=
  (asymmetric x).prod (asymmetric (x ^^ s))
def uncertainty (s : Bool) := conditionalEntropy fair (pair s)

theorem even : uncertainty false = (5/8) * hNat (1/5) := by
  norm_num [uncertainty,conditionalEntropy,pair,asymmetric,Fintype.sum_prod_type,
    Fintype.sum_bool,Selection.Dist.prod_apply,Erasure.fair_eval,atom_apply,hNat]
  ring

theorem odd : uncertainty true = log 2 / 2 := by
  norm_num [uncertainty,conditionalEntropy,pair,asymmetric,Fintype.sum_prod_type,
    Fintype.sum_bool,Selection.Dist.prod_apply,Erasure.fair_eval,atom_apply,hNat]
  rw [one_div (2:ℝ),Real.log_inv]
  ring

theorem differs : uncertainty false < uncertainty true := by
  have he : (5:ℝ)^5 < 2^12 := by norm_num
  have hl := log_lt_log (by positivity) he
  rw [Real.log_pow,Real.log_pow] at hl
  have hh : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow];norm_num
  rw [even,odd,hNat,show (1:ℝ)-1/5=4/5 by norm_num,
      Real.log_div (by norm_num) (by norm_num),Real.log_one,
      Real.log_div (by norm_num) (by norm_num),hh]
  push_cast at hl
  linarith

variable {n : ℕ}

theorem independent {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : Fin n → Selection.Dist A) (K : Fin n → A → Selection.Dist B) {b : ℝ} (hb : 1 ≤ b)
    (hu : ∀ i, Chan (kernelTest (K i)) b) :
    conditionalEntropy (joint p) (rowLaw K) = ∑ i, conditionalEntropy (p i) (K i) := by
  have hh := testRow_chan hb hu
  have hc : Chan (kernelTest (rowLaw K)) (b^n) := by rwa [row_test] at hh
  have he : known (joint p) (testRow (fun i => kernelTest (K i))) =
      ∑ i, known (p i) (kernelTest (K i)) := by
    rw [testRow, known_stack hb (fun i => (hu i).lift_map _)]
    refine sum_congr rfl fun i _ => ?_
    exact joint_one p i (fun x => kernelTest (K i) fun d => phi (d x))
  rw [← plain_entropy _ _ hc,← row_test K,hh.site_entropy,he,entropy_joint,gain_testRow hb hu]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => ((hu i).site_entropy (p i)).symm.trans (plain_entropy _ _ (hu i))


/-- For any lift permutation, the first bit of each pair parametrizes
the uniform coset, and grouping its outputs in that order is lossless. -/
def choices (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    (Fin n → Bool) ≃ {xy : (Fin n → Bool) × (Fin n → Bool) //
      ∀ i, (xy.1 i ^^ xy.2 (σ i)) = s i} where
  toFun x := ⟨(x,fun j => x (σ.symm j) ^^ s (σ.symm j)),fun i => by simp⟩
  invFun u := u.val.1
  left_inv x := rfl
  right_inv u := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    change (u.val.1 (σ.symm j) ^^ s (σ.symm j)) = u.val.2 j
    rw [← u.property];simp

def grouped (σ : Equiv.Perm (Fin n)) (s x : Fin n → Bool) :=
  let xy := (choices σ s x).val
  joint (fun i => (asymmetric (xy.1 i)).prod (asymmetric (xy.2 (σ i))))

def coded (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :=
  conditionalEntropy (joint fun _ : Fin n => fair) (grouped σ s)

theorem disjoint (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    coded σ s = ∑ i, uncertainty (s i) := by
  have he : grouped σ s = rowLaw (fun i => pair (s i)) := by
    funext x
    simp [grouped,choices,rowLaw,pair]
  rw [coded,he]
  exact independent _ _ (by norm_num : (1:ℝ) ≤ max 2 (Fintype.card (Bool × Bool):ℝ))
    (fun i => (local_block (pair (s i))).toChan)

theorem pair_gap [NeZero n] (σ : Equiv.Perm (Fin n)) :
    coded σ (fun _ => false) / (2*n) <
      (joint (fun _ : Fin n => fair)).E (coded σ) / (2*n) := by
  have hh : fair.E uncertainty = uncertainty true / 2 + uncertainty false / 2 := by
    rw [Selection.Dist.E,Fintype.sum_bool,Erasure.fair_eval,Erasure.fair_eval]
    ring
  have h : uncertainty false < fair.E uncertainty := by rw [hh];linarith [differs]
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [div_lt_div_iff_of_pos_right (by positivity),funext (disjoint σ),
    Selection.Dist.sum _ univ (fun (s : Fin n → Bool) (i : Fin n) => uncertainty (s i))]
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
    rw [joint_one (fun _ : Fin n => fair) i uncertainty]
    exact h
end Codes.Cosets
