module

public import Capacity.Encoder

/-! The parity incidence count, encoding size and a gate bound suitable
for diagonal sequences at the boundary of the region. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

namespace MAC
variable {ι : Type} [Fintype ι] {X : ι → Type}
def density (R : ι → ℝ) (d : ℕ) := 32*d * ∑ i,(positive R i + 2)

namespace Family
variable (A : Family X) (R : ι → ℝ)

def rows (s : ℕ) := Fintype.card ((A.net s).Loc × A.U.P.Coord)
def edges (s : ℕ) := Fintype.card ((A.net s).Loc × A.U.P.Wire)

theorem row_degree (s : ℕ) : A.edges s = A.rows s*32 := by
  unfold rows edges
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,mul_assoc]
  simp [Port, mul_assoc]

theorem total_edges {V : ι → ℝ} (hh : A.U.thin V)
    (hu : ∀ i, positive V i ≤ positive R i) (s : ℕ) :
    (A.edges s:ℝ) ≤ A.uses s*density R A.U.P.d := by
  rw [row_degree,rows,Fintype.card_prod,Layout.card_coord,uses,density]
  have he (i : ι) : (A.U.P.n i:ℝ) ≤ (A.U.B:ℝ)*(positive R i+2)*A.U.P.d := by
    rw [Layout.n,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((hh i).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (hu i) _) (by positivity))) (by positivity)
  have ht := sum_le_sum (s:=univ) (fun i _ ↦ he i)
  rw [← sum_mul,← mul_sum] at ht
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg (α:=ℝ) (A.plan.size s))) (by norm_num : (0:ℝ) ≤ 32)).trans_eq ?_
  ring

variable [DecidableEq ι]

theorem read_mono (s : ℕ) {Y Z : Type} [Fintype Y] [Fintype Z]
    (h : Fintype.card Y ≤ Fintype.card Z) :
    A.readCost R s Y ≤ A.readCost R s Z := by
  unfold readCost
  rw [Fintype.card_fun,Fintype.card_fun]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))) _

theorem read_power (k p : ℕ) :
    ∀ᶠ s in atTop,∀ (Y : Type) [Fintype Y],Fintype.card Y ≤ k →
      A.readCost R s Y ^ p ≤ A.uses s^(p+1) := by
  obtain ⟨c,d,h⟩ := A.near R (Fin k)
  filter_upwards [eventually_ge_atTop (c^p + d*p + 4)] with s hs
  intro Y _ hy
  rw [pow_succ]
  refine (Nat.pow_le_pow_left ((A.read_mono R s
    (hy.trans_eq (Fintype.card_fin k).symm)).trans (h s)) p).trans ?_
  rw [mul_pow,mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ ((dominates_poly (c^p) (d*p) (A.rounds s)
    (hs.trans (Nat.le_add_left _ _))).trans (A.rounds_bound s))

variable [∀ i,Fintype (X i)]
omit [DecidableEq ι] in
theorem write_power : ∀ᶠ s in atTop,∀ i,A.writeCost R s i ≤ A.uses s^3 := by
  let c := fun i ↦ Fintype.card (X i) * (A.U.P.n i*2*(⌈R i⌉₊+1)+2^A.U.P.n i*(A.U.P.n i+1))
  filter_upwards [A.grows.eventually (eventually_ge_atTop (∑ i,c i))] with s hs
  intro i
  rw [show (3:ℕ)=2+1 from rfl,pow_succ]
  exact (A.write_quadratic R s i).trans (Nat.mul_le_mul_left _
    ((single_le_sum (f:=c) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hs))

end Family
end MAC
end
end Capacity

