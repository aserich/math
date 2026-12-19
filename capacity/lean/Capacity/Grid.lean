module

public import Capacity.Compress
public import Capacity.Code

/-! A finite grid protecting arbitrarily many finite-output tables.
An eight-bit margin is reserved per nonempty cut of a whole batch. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)

def resolution := (∑ i,P.k i)+10
abbrev Alphabet := Ch.Cell P.Visible P.resolution
def dimension := Fintype.card P.Visible * Fintype.card P.Alphabet

theorem weaken {h : ℕ} (hh : P.resolution ≤ h) {Q Q' : Ch P.Visible}
    {δ : ℝ} (hd : δ ≤ 10) (hs : P.Meets Q δ)
    (ht : ∀ S, share h * P.I Q S - 1 ≤ P.I Q' S) :
    P.Meets Q' (δ-2) := by
  intro S hS
  have ha : (∑ i ∈ S,(P.k i:ℝ)) ≤ ∑ i,(P.k i:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
  have he : (∑ i,(P.k i:ℝ))+10 ≤ (h:ℝ) := by
    unfold resolution at hh
    exact_mod_cast hh
  have hg := hs S hS
  unfold slack at hg ⊢
  have hb : (∑ i ∈ S,(P.k i:ℝ))+δ ≤ P.I Q S := by linarith
  linarith only [mul_le_mul_of_nonneg_left hb (share_range h).1,
    share_loss (r:=(∑ i ∈ S,(P.k i:ℝ))+δ) (h:=h) (by linarith),
    ht S]

theorem compressed_good (Q : Ch P.Visible) (hs : P.Meets Q 8) :
    P.Meets (Q.compressed P.resolution) 6 := by
  rw [show (6:ℝ)=8-2 by norm_num]
  exact P.weaken le_rfl (by norm_num) hs (fun _ ↦ Q.compressed_gain _ _ _)

end Layout

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι)

def precision := Fintype.card N.Loc + N.P.resolution
def denominator := (N.precision+1)*Fintype.card N.P.Alphabet
instance : NeZero N.denominator := ⟨(Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos).ne'⟩
abbrev Grid := N.P.Visible → Freq N.P.Alphabet N.denominator
def testCh (r : N.Grid) : Ch N.P.Visible := Ch.table fun a ↦ (r a).law

theorem count_grid : Fintype.card N.Grid ≤ (N.denominator+1)^N.P.dimension := by
  rw [Fintype.card_fun,Layout.dimension,mul_comm (Fintype.card N.P.Visible),pow_mul]
  exact Nat.pow_le_pow_left (Freq.size _ _) _

def rounded (Q : Ch N.P.Visible) : N.Grid :=
  fun a ↦ Freq.upward ((Q.law a).map (Q.quant N.P.resolution))
    (le_refl ((N.precision+1)*Fintype.card N.P.Alphabet)) 0

theorem rounded_le (Q : Ch N.P.Visible) (a : N.P.Visible) (z : N.P.Alphabet) :
    share N.precision * (Q.law a).map (Q.quant N.P.resolution) z ≤ (N.rounded Q a).law z :=
  Freq.upward_le _ (le_refl ((N.precision+1)*Fintype.card N.P.Alphabet)) 0 z

theorem rounded_meets (Q : Ch N.P.Visible) (hs : N.P.Meets Q 8) :
    N.P.Meets (N.testCh (N.rounded Q)) 4 := by
  let r := N.rounded Q
  have hr := N.rounded_le Q
  rw [show (4:ℝ)=6-2 by norm_num]
  refine N.P.weaken (Nat.le_add_left _ _ : N.P.resolution ≤ N.precision) (by norm_num)
    (N.P.compressed_good Q hs) ?_
  intro S
  exact Ch.gain_dominated N.P.prior (Ch.see (N.P.other S))
    (fun a ↦ (Q.law a).map (Q.quant N.P.resolution)) (fun a ↦ (r a).law)
    (share_range _) hr

def targetBound (s : ℕ) :=
  ((N.denominator:ℝ)+1)^N.P.dimension * (Fintype.card N.Loc*(N.P.C*(tailZ s/2)))

variable {M : ι → ℕ}
abbrev Seed := N.Keys × N.Sheet
def roll := (FD.unif N.Keys).tensor (FD.unif N.Sheet)
def draw (gen : ∀ K,N.Matrices K M) (z : N.Seed) : N.Code M :=
  ⟨z.1,z.2,gen z.1⟩

namespace Code
variable {N : Net ι} (C : N.Code M)

open Classical in
def test (t : ℕ) (r : N.Grid) :=
  if N.P.Meets (N.testCh r) 4 then C.failure (N.testCh r) t else 0

def risk (t : ℕ) := ∑ r,C.test t r

theorem test_nn (t : ℕ) (r : N.Grid) : 0 ≤ C.test t r := by
  unfold test
  split
  · exact C.failure_nn _ _
  exact le_rfl

theorem risk_nn (t : ℕ) : 0 ≤ C.risk t := sum_nonneg fun r _ ↦ C.test_nn t r

theorem by_risk (t : ℕ) (r : N.Grid) (hr : N.P.Meets (N.testCh r) 4) :
    C.failure (N.testCh r) t ≤ C.risk t := by
  have he : C.test t r = C.failure (N.testCh r) t := ite_eq_left hr
  rw [← he]
  exact single_le_sum (f:=C.test t) (fun u _ ↦ C.test_nn t u) (mem_univ r)
end Code

theorem mean_risk (gen : ∀ K,N.Matrices K M)
    {J T : ℕ} (hs : N.P.Steps 4 N.F.w N.F.L J T) (s : ℕ)
    (ht : 4*(T+s) ≤ N.depth) :
    N.roll.E (fun z ↦ (N.draw gen z).risk (T+s)) ≤ N.targetBound s := by
  let b := Fintype.card N.Loc*(N.P.C*(tailZ s/2))
  have hb : 0 ≤ b := by
    have hc : 0 ≤ N.P.C := sum_nonneg fun _ _ ↦ by positivity
    have hp := tailZ_pos s
    unfold b
    positivity
  have he (r : N.Grid) : N.roll.E (fun z ↦ (N.draw gen z).test (T+s) r) ≤ b := by
    by_cases hr : N.P.Meets (N.testCh r) 4
    · simp only [Code.test,hr,ite_true,roll,FD.tensor_E]
      exact N.random_code M (N.testCh r) gen hs hr s ht
    simpa only [Code.test,hr,ite_false,FD.const] using hb
  simp only [Code.risk,FD.sum]
  refine (sum_le_sum (s:=univ) (fun r _ ↦ he r)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast N.count_grid :
    (Fintype.card N.Grid:ℝ) ≤ ((N.denominator:ℝ)+1)^N.P.dimension) hb

theorem common_code (hm : N.Room M)
    {J T : ℕ} (hs : N.P.Steps 4 N.F.w N.F.L J T) (s : ℕ)
    (ht : 4*(T+s) ≤ N.depth) :
    ∃ C : N.Code M,∀ r : N.Grid,N.P.Meets (N.testCh r) 4 →
      C.failure (N.testCh r) (T+s) ≤ N.targetBound s := by
  let gen := fun K ↦ Classical.choice (N.generators M hm K)
  obtain ⟨z,hz⟩ := N.roll.exists_le fun z ↦ (N.draw gen z).risk (T+s)
  exact ⟨N.draw gen z,fun r hr ↦ ((N.draw gen z).by_risk (T+s) r hr).trans
    (hz.trans (N.mean_risk gen hs s ht))⟩

end Net
end
end Capacity

