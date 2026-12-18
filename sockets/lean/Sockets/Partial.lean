module
public import Sockets.Matching

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {C : ℝ} {D : Finset X} {E : Finset Y} {e : X → Y}

theorem partial_upper (p : Dist X) (q : Dist Y) (A : Finset X)
    (hi : Function.Injective e) (hw : ∀ x ∈ A, p x ≤ q (e x))
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ y, |g y| ≤ C)
    (he : ∀ x ∈ A, f x = g (e x)) :
    p.E f - q.E g ≤ 2*C * p.E (fun x => if x ∈ A then 0 else 1) := by
  let H x := f x + C - 2*C*(if x ∈ A then 0 else 1)
  have hn (y) : 0 ≤ g y + C := by linarith [(abs_le.mp (hg y)).1]
  have hh (x) : p x * H x ≤ q (e x) * (g (e x) + C) := by
    by_cases h : x ∈ A
    · simp only [H,h,ite_true,mul_zero,sub_zero,he x h]
      exact mul_le_mul_of_nonneg_right (hw x h) (hn _)
    exact (mul_nonpos_of_nonneg_of_nonpos (p.nn x)
      (show H x ≤ 0 by simp only [H,h,ite_false];linarith [(abs_le.mp (hf x)).2])).trans
        (mul_nonneg (q.nn _) (hn _))
  have hu : p.E H ≤ q.E (fun y => g y + C) :=
    sum_le_sum_of_injOn e hi.injOn (subset_univ _) (fun x _ => hh x)
      (fun y _ _ => mul_nonneg (q.nn _) (hn y))
  unfold H at hu
  rw [p.sub,p.add,p.const,p.left,q.add,q.const] at hu
  linarith

theorem partial_bound (p : Dist X) (q : Dist Y) (A : Finset X)
    (hi : Function.Injective e) (hw : ∀ x ∈ A, p x ≤ q (e x))
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ y, |g y| ≤ C)
    (he : ∀ x ∈ A, f x = g (e x)) :
    |p.E f - q.E g| ≤ 2*C * p.E (fun x => if x ∈ A then 0 else 1) := by
  refine abs_le.mpr ⟨?_,partial_upper p q A hi hw hf hg he⟩
  have hh := partial_upper p q A hi hw (f := fun x => -1 * f x) (g := fun y => -1 * g y)
    (fun x => by simpa using hf x) (fun y => by simpa using hg y)
    (fun x hx => by rw [he x hx])
  rw [p.left,q.left] at hh
  linarith

theorem partial_lottery (hD : D.Nonempty) (hE : E.Nonempty) (hsize : E.card ≤ D.card)
    (A : Finset X) (hi : Function.Injective e) (hh : ∀ x ∈ A, e x ∈ E)
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ y, |g y| ≤ C)
    (he : ∀ x ∈ A, f x = g (e x)) :
    |(lottery hD).E f - (lottery hE).E g| ≤ 2*C * ((D \ A).card * (D.card:ℝ)⁻¹) := by
  have hw (x) (hx : x ∈ A) : lottery hD x ≤ lottery hE (e x) := by
    rw [lottery_at hE,ite_eq_left (hh x hx)]
    exact (lottery_bound hD x).trans (inv_anti₀ (Nat.cast_pos.mpr (card_pos.mpr hE))
      (Nat.cast_le.mpr hsize))
  refine (partial_bound _ _ A hi hw hf hg he).trans_eq ?_
  have h (x) : (if x ∈ A then 0 else 1 : ℝ) = if x ∉ A then 1 else 0 := by by_cases z : x ∈ A <;> simp [z]
  rw [lottery_E]
  simp only [h,sum_boole,div_eq_mul_inv]
  rw [show D.filter (fun x => x ∉ A) = D \ A by ext; simp]

end
end Sockets

