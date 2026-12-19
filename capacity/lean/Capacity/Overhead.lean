module

public import Capacity.LearnCircuit

/-! The length of training and the per-bit lookup cost are polynomial
in the logarithm of length for each fixed design. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Poly

theorem pow {z f : ℕ → ℕ} (h : Poly z f) (n : ℕ) : Poly z (fun s ↦ f s^n) := by
  obtain ⟨a,b,hb⟩ := h
  refine ⟨a^n,b*n,fun s ↦ (Nat.pow_le_pow_left (hb s) n).trans_eq ?_⟩
  rw [mul_pow,pow_mul]

theorem lookup {z f : ℕ → ℕ} (h : Poly z f) (hz : ∀ s,0 < z s) (a b n k : ℕ) :
    Poly z (fun s ↦ Gates.selectCost a b (f s) n k) := by
  have step := h.add (Poly.const _ 1) hz
  have e := (h.mul ((Poly.const z n).add step hz)).add (Poly.const z 1) hz
  have inner := (Poly.const z a).mul (((Poly.const z b).mul e).add (Poly.const z 1) hz)
  exact ((step.pow b).pow a).mul (((inner.add (Poly.const _ k) hz).add
    (Poly.const _ 1) hz).add (Poly.const _ 1) hz)

end Poly
namespace MAC.Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    (A : Family X) (R : ι → ℝ) (Y : Type) [Fintype Y]

omit [DecidableEq ι] in
theorem geom_poly (b : ℕ) : Poly A.scale (fun s ↦ b^s) := by
  refine ⟨1,b,fun s ↦ ?_⟩
  rw [one_mul,scale,← pow_mul,mul_comm,pow_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le s).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.le_add_left _ _))

theorem pilots_poly : Poly A.scale (fun s ↦ A.pilots R s Y) := by
  have he := (Poly.const A.scale A.U.P.resolution).add
    ((Poly.const _ 2).mul A.leaves_poly) A.scale_pos
  exact ((((Poly.const _ 2).mul he).mul (Poly.const _ (Fintype.card (A.Obs R Y)))).pow 2).mul
    (A.geom_poly 15)

def overhead (s : ℕ) := Fintype.card (A.TrainingTime R s Y)

theorem overhead_poly : Poly A.scale (A.overhead R Y) := by
  have he (s : ℕ) : A.overhead R Y s = A.U.B*A.pilots R s Y*Fintype.card A.U.P.Visible := by
    rw [overhead,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [funext he]
  exact ((Poly.const _ _).mul (A.pilots_poly R Y)).mul (Poly.const _ _)

theorem lengths (s : ℕ) : A.symbolsSent R s Y = A.overhead R Y s + A.uses s := by
  rw [symbolsSent,Fintype.card_sum,A.card_time]
  rfl

theorem longer (s : ℕ) : A.uses s ≤ A.symbolsSent R s Y := by
  rw [A.lengths R Y s]
  exact Nat.le_add_left _ _

omit [DecidableEq ι] in
theorem dominates {f : ℕ → ℕ} (hf : Poly A.scale f) : ∀ᶠ s in atTop,f s ≤ A.uses s := by
  obtain ⟨c,d,h⟩ := hf
  filter_upwards [eventually_ge_atTop (c+d+4)] with s hs
  exact (h s).trans ((dominates_poly c d (A.rounds s)
    (hs.trans (Nat.le_add_left _ _))).trans (A.rounds_bound s))

theorem fraction :
    Tendsto (fun s ↦ (A.overhead R Y s:ℝ)/A.uses s) atTop (𝓝 0) := by
  have he := (A.overhead_poly R Y).mul (A.geom_poly 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [A.dominates he] with s hs
  have hn := A.uses_pos s
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left (A.overhead R Y s) (Nat.lt_two_pow_self (n:=s))).trans hs

theorem twice : ∀ᶠ s in atTop,A.symbolsSent R s Y ≤ 2*A.uses s := by
  filter_upwards [A.dominates (A.overhead_poly R Y)] with s hs
  rw [A.lengths R Y s,two_mul]
  exact Nat.add_le_add_right hs _

theorem pilot_rates (hR : ∀ i,0 ≤ R i) (i : ι) :
    Tendsto (fun s ↦ (A.bits R s i:ℝ)/A.symbolsSent R s Y) atTop (𝓝 (R i)) := by
  have h := (A.rates hR i).div ((A.fraction R Y).add_const 1) (by norm_num)
  rw [zero_add,div_one] at h
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [A.lengths R Y s,rate,Nat.cast_add]
  have hn := A.uses_pos s
  field_simp

def learningCost (s : ℕ) :=
  Fintype.card A.U.P.Visible*A.width s*A.learnedEntryCost R s Y +
  (∑ i,⌈R i⌉₊)*Logic.compareCost (A.leaves s) (A.width s)

theorem learn_poly : Poly A.scale (A.learningCost R Y) :=
  (((Poly.const _ _).mul A.width_poly).mul
    ((A.pilots_poly R Y).lookup A.scale_pos _ _ _ _)).add
    ((Poly.const _ _).mul (A.leaves_poly.compare A.width_poly A.scale_pos)) A.scale_pos

theorem learning_bound (s : ℕ) :
    A.learnCost R s Y ≤ A.uses s*A.learningCost R Y s := by
  rw [learnCost,learningCost,mul_add (A.uses s)]
  apply Nat.add_le_add
  · rw [entryCount,← mul_assoc (A.uses s),← mul_assoc (A.uses s)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ A.U.hB)))
  rw [← mul_assoc (A.uses s)]
  exact Nat.mul_le_mul_right _ (count_bits R _)

theorem learn_near :
    ∃ c d : ℕ,∀ s,A.learnCost R s Y ≤ A.uses s*(c*A.scale s^d) := by
  obtain ⟨c,d,h⟩ := A.learn_poly R Y
  exact ⟨c,d,fun s ↦ (A.learning_bound R Y s).trans (Nat.mul_le_mul_left _ (h s))⟩

theorem learn_power (p : ℕ) :
    ∀ᶠ s in atTop,A.learnCost R s Y^p ≤ A.symbolsSent R s Y^(p+1) := by
  filter_upwards [A.dominates ((A.learn_poly R Y).pow p)] with s hs
  refine le_trans ?_ (Nat.pow_le_pow_left (A.longer R Y s) _)
  rw [pow_succ]
  refine (Nat.pow_le_pow_left (A.learning_bound R Y s) p).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hs

end MAC.Family
end
end Capacity

