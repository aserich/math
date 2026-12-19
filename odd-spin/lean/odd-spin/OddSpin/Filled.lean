module
public import OddSpin.Evolution

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # All paths marked: the logarithmic series -/

open Set
variable {X : Type} {n k : ℕ} {ms : List ℝ} {D : X → ℝ} {t : ℝ} {F : Observable}

def filled (F : Observable) (n : ℕ) := ∫ T, F n (Finset.range n) T ∂law n

lemma filled_step (h : Known ms F) (hn : 0<n) :
    filled (step F) n = -(n:ℝ) * filled F (n+1) := by
  obtain ⟨_,hb⟩ := (h _ _ (range_small (n+1))).bound
  have he := grow_integral hn (h _ _ (range_small (n+1))).meas hb
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold filled
  rw [he]
  simp only [step,Finset.sdiff_self,Finset.sum_empty,zero_sub,integral_neg,Finset.range_add_one]
  field_simp

lemma filled_coef (h : Known ms F) (hn : 0<n) (j : ℕ) :
    filled (coef F j) n = (-1:ℝ)^j * ((n+j-1).choose j:ℝ) * filled F (n+j) := by
  induction j generalizing n with
  | zero => simp [coef]
  | succ j ih =>
    have h₁ : filled (coef F (j+1)) n = ((j:ℝ)+1)⁻¹ * filled (step (coef F j)) n :=
      integral_const_mul _ _
    have h₂ : ((n+j.succ-1).choose (j+1):ℝ) * (j+1:ℝ) =
        ((n+1+j-1).choose j:ℝ) * n := by
      norm_cast
      rw [Nat.choose_succ_right_eq,show n+j.succ-1 = n+1+j-1 by omega,
        show n+1+j-1-j = n by omega]
    rw [h₁,filled_step (h.coef j) hn,ih (Nat.succ_pos _),pow_succ,
      show n+j.succ = n+1+j by omega]
    rw [show n+j.succ = n+1+j by omega] at h₂
    field_simp
    linear_combination filled F (n+1+j) * h₂

def moment (x : Tower X ms) (v : X → ℝ) (n : ℕ) (T : Shape) :=
  test x T (Finset.range n) (fun _ => v)

def power (x : Tower X ms) (v : X → ℝ) (n : ℕ) :=
  ∫ T, moment x v n T ∂law n

lemma moment_reads (x : Tower X ms) (v : X → ℝ) (n : ℕ) : Reads n ms (moment x v n) :=
  test_reads _ _ (range_small _)

lemma moment_bd (x : Tower X ms) (hd : ∀ a, |D a| ≤ 1) (n : ℕ) (T : Shape) :
    |moment x D n T| ≤ 1 :=
  test_unit _ _ (fun _ _ => hd)

lemma power_bd (x : Tower X ms) (hd : ∀ a, |D a| ≤ 1) (n : ℕ) : |power x D n| ≤ 1 :=
  Replica.avg_bdd (ν:=law n) (fun T => moment_bd x hd n T)

lemma filled_obs (x : Tower X ms) (v : X → ℝ) (n : ℕ) :
    filled (obs x v (fun _ _ => 1)) n = power x v n := by
  refine integral_congr_ae (Eventually.of_forall fun T => agree_test x T ?_)
  intro i hi a
  simp [marked,hi]

lemma filled_unit (x : Tower X ms) (v : X → ℝ) (hm : Allowed ms) : power x v 1 = mean x v := by
  have he : ∀ᵐ T ∂law 1, moment x v 1 T = mean x v := by
    filter_upwards [valid_ae 1] with T h
    rw [moment,Finset.range_one,test_single _ hm h zero_lt_one]
  simpa [power] using integral_congr_ae he

lemma filled_first (x : Tower X ms) (v : X → ℝ) (j : ℕ) :
    filled (coef (obs x v (fun _ _ => 1)) j) 1 = (-1:ℝ)^j * power x v (j+1) := by
  rw [filled_coef (obs_known _ _ _) zero_lt_one,filled_obs,Nat.add_comm 1 j]
  simp


end
end OddSpin.Layer
