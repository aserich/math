module

public import Capacity.Grid

/-! A single graph, affine translate and generator for all admissible
finite-output batch channels. Only the receiver depends on the table. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD

theorem product_transfer {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    (p q : I → FD Y) {h : ℕ} (hh : 0 < h) (hs : Fintype.card I ≤ h)
    (hu : ∀ i y,share h*p i y ≤ q i y)
    (f : (I → Y) → ℝ) (hf : ∀ y,0 ≤ f y) :
    (pi p).E f ≤ exp 1 * (pi q).E f := by
  have hc : 0 < (h:ℝ) := by exact_mod_cast hh
  have hw (i : I) (y : Y) : p i y ≤ (1/(h:ℝ)+1)*q i y := by
    have hx := hu i y
    unfold share at hx
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hx
    field_simp
    linarith only [hx]
  have hv : (1/(h:ℝ)+1)^Fintype.card I ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
    rw [← exp_nat_mul,exp_le_exp,← mul_div_assoc,mul_one,div_le_one hc]
    exact_mod_cast hs
  rw [E,E,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf y)
  rw [pi_apply,pi_apply]
  refine (prod_le_prod₀ (fun i _ ↦ (p i).nn (y i)) (fun i _ ↦ hw i (y i))).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ]
  exact mul_le_mul_of_nonneg_right hv (prod_nonneg fun _ _ ↦ FD.nn _ _)

end FD

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι)

def errBound (s : ℕ) := exp 1 * N.targetBound s

namespace Code
variable {N : Net ι} {M : ι → ℕ} (C : N.Code M) (Q : Ch N.P.Visible)

def block (read : (N.Loc → Q.Y) → Payload M) : ℝ :=
  (FD.unif (Payload M)).E fun b ↦ (N.channel Q (C.input b)).E fun y ↦
    flag (read y ≠ b)

theorem block_nn (read : (N.Loc → Q.Y) → Payload M) : 0 ≤ C.block Q read :=
  FD.nonneg _ fun _ ↦ FD.nonneg _ fun _ ↦ flag_nn _

def matched (r : N.Grid) (t : ℕ) (y : N.Loc → Q.Y) :=
  C.receiver (N.testCh r) t (fun l ↦ Q.quant N.P.resolution (y l))

theorem transfer (r : N.Grid) (t : ℕ)
    (h : ∀ a z,share N.precision * (Q.law a).map (Q.quant N.P.resolution) z ≤ (r a).law z) :
    C.block Q (C.matched Q r t) ≤ exp 1 * C.failure (N.testCh r) t := by
  rw [block,failure,← FD.mul_left]
  refine FD.mono _ fun b ↦ ?_
  let p := fun l ↦ Q.law (C.input b l).1
  let f := fun y : N.Loc → N.P.Alphabet ↦ flag (C.receiver (N.testCh r) t y ≠ b)
  refine le_trans (le_of_eq ?_) (FD.product_transfer
    (fun l ↦ (p l).map (Q.quant N.P.resolution))
    (fun l ↦ (r (C.input b l).1).law)
    (h:=N.precision) (Nat.add_pos_left Fintype.card_pos _)
    (Nat.le_add_right _ _) (fun _ ↦ h _) f (fun _ ↦ flag_nn _))
  rw [← FD.pi_map p (fun _ ↦ Q.quant N.P.resolution),FD.map_E]
  rfl

def Protected (t s : ℕ) : Prop :=
  ∀ Q : Ch N.P.Visible,N.P.Meets Q 8 →
    C.block Q (C.matched Q (N.rounded Q) t) ≤ N.errBound s

def poor (t : ℕ) (u : ℝ) :=
  ∃ V : Ch N.P.Visible,N.P.Meets V 8 ∧
    u < C.block V (C.matched V (N.rounded V) t)

theorem poor_le (t : ℕ) (u : ℝ) : u*flag (C.poor t u) ≤ exp 1*C.risk t := by
  by_cases h : C.poor t u
  · rw [flag_one h,mul_one]
    obtain ⟨V,hV,hu⟩ := h
    exact (hu.le.trans (C.transfer V _ t (N.rounded_le V))).trans
      (mul_le_mul_of_nonneg_left (C.by_risk t _ (N.rounded_meets V hV)) (exp_pos _).le)
  rw [flag_zero h,mul_zero]
  exact mul_nonneg (exp_pos _).le (C.risk_nn _)

end Code

/-- Uniform Markov bound, for any systematic generator rule chosen
before the affine shift is drawn. -/
theorem ensemble {M : ι → ℕ} (gen : ∀ K,N.Matrices K M)
    {J T : ℕ} (hs : N.P.Steps 4 N.F.w N.F.L J T) (s : ℕ)
    (ht : 4*(T+s) ≤ N.depth) (u : ℝ) :
    u*N.roll.E (fun z ↦ flag ((N.draw gen z).poor (T+s) u)) ≤ N.errBound s := by
  rw [← FD.mul_left]
  refine (N.roll.mono (fun z ↦ (N.draw gen z).poor_le (T+s) u)).trans ?_
  rw [FD.mul_left]
  exact mul_le_mul_of_nonneg_left (N.mean_risk gen hs s ht) (exp_pos _).le

theorem universal {M : ι → ℕ} (hm : N.Room M)
    {J T : ℕ} (hs : N.P.Steps 4 N.F.w N.F.L J T) (s : ℕ)
    (ht : 4*(T+s) ≤ N.depth) :
    ∃ C : N.Code M,C.Protected (T+s) s := by
  obtain ⟨C,hC⟩ := N.common_code hm hs s ht
  refine ⟨C,fun Q hQ ↦ ?_⟩
  exact (C.transfer Q (N.rounded Q) (T+s) (N.rounded_le Q)).trans
    (mul_le_mul_of_nonneg_left (hC _ (N.rounded_meets Q hQ)) (exp_pos 1).le)

end Net
end
end Capacity

