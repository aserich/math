module
public import Cycles.Policy
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section
namespace Cycles
noncomputable section
open Finset
open scoped Classical

namespace Dist
variable {X : Type} [Fintype X] (p : Dist X)

def event (A : X → Prop) := p.E (fun x => if A x then 1 else 0)

theorem event_pos (hp : ∀ x, 0 < p x) {A : X → Prop} (ha : ∃ x, A x) :
    0 < p.event A := by
  obtain ⟨a,ha⟩ := ha
  simp only [event,E]
  exact sum_pos' (fun x _ => mul_nonneg (p.nn x) (by split <;> simp))
    ⟨a,mem_univ _,by rw [ite_eq_left ha,mul_one]; exact hp a⟩

/-- Conditional distribution on a finite event. The default at a null
event is irrelevant for positive-mass conditioning. -/
def given (A : X → Prop) : Dist X :=
  if h : 0 < p.event A then
    ⟨fun x => p x * (if A x then 1 else 0) / p.event A,
      fun x => div_nonneg (mul_nonneg (p.nn x) (by split <;> simp)) h.le,by
        rw [← sum_div]; exact div_self h.ne'⟩
  else p

theorem given_apply {A : X → Prop} (ha : 0 < p.event A) (x : X) :
    p.given A x = p x * (if A x then 1 else 0) / p.event A := by
  rw [given,dite_eq_left ha]

theorem given_out {A : X → Prop} (ha : 0 < p.event A) {x : X} (hx : ¬ A x) :
    p.given A x = 0 := by simp [p.given_apply ha,hx]

theorem given_true : p.given (fun _ => True) = p := by
  have he : p.event (fun _ => True) = 1 := by simp [event]
  apply Dist.ext; intro x
  simp [p.given_apply (show 0 < p.event (fun _ => True) by rw [he]; norm_num),he]

variable [DistribLattice X]
def LSM := ∀ x y : X, p x * p y ≤ p (x ⊓ y) * p (x ⊔ y)

theorem holley_given {A B : X → Prop} (hp : p.LSM) (ha : 0 < p.event A) (hb : 0 < p.event B)
    (h : ∀ x y, A x → B y → A (x ⊓ y) ∧ B (x ⊔ y)) :
    ∀ x y, p.given A x * p.given B y ≤ p.given A (x ⊓ y) * p.given B (x ⊔ y) := by
  intro x y
  by_cases hx : A x
  · by_cases hy : B y
    · obtain ⟨h1,h2⟩ := h x y hx hy
      simp only [p.given_apply ha,p.given_apply hb,ite_eq_left hx,ite_eq_left hy,
        ite_eq_left h1,ite_eq_left h2,mul_one,div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hp x y) (mul_pos ha hb).le
    rw [p.given_out hb hy,mul_zero]
    exact mul_nonneg ((p.given A).nn _) ((p.given B).nn _)
  rw [p.given_out ha hx,zero_mul]
  exact mul_nonneg ((p.given A).nn _) ((p.given B).nn _)

theorem ordered {A B : X → Prop} (hp : p.LSM) (ha : 0 < p.event A) (hb : 0 < p.event B)
    (h : ∀ x y, A x → B y → A (x ⊓ y) ∧ B (x ⊔ y)) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hm : Monotone f) :
    (p.given A).E f ≤ (p.given B).E f := by
  have hh := holley (p.given A).val (p.given B).val f hf (p.given A).nn (p.given B).nn
    hm ((p.given A).one.trans (p.given B).one.symm) (p.holley_given hp ha hb h)
  simpa only [E,mul_comm] using hh

end Dist

namespace Marginal
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def Same (S : Finset I) (x y : I → X) := ∀ i ∈ S, x i = y i

def slice (A : (I → X) → Prop) (S : Finset I) (x y : I → X) := A y ∧ Same S y x

def Full (A : (I → X) → Prop) (S : Finset I) :=
  ∀ x, ∃ y, slice A S x y

variable {A : (I → X) → Prop} {S T : Finset I} {x y : I → X}

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem slice_eq (h : Same S x y) : slice A S x = slice A S y := by
  funext z; apply propext
  unfold slice Same
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem Full.sub (h : Full A S) (ht : T ⊆ S) : Full A T := by
  intro z
  obtain ⟨w,hw,he⟩ := h z
  exact ⟨w,hw,fun i hi => he i (ht hi)⟩

variable (p : Dist (I → X)) (hp : ∀ x, 0 < p x)

include hp
theorem balance (hs : Full A S) (x y : I → X) :
    p.given A x * p.given (slice A S x) y = p.given A y * p.given (slice A S y) x := by
  have ha := p.event_pos hp (show ∃ z, A z from ⟨_,(hs x).choose_spec.1⟩)
  have hx := p.event_pos hp (hs x)
  have hy := p.event_pos hp (hs y)
  have h : Same S y x ↔ Same S x y := by unfold Same; simp [eq_comm]
  by_cases he : Same S x y
  · rw [p.given_apply ha,p.given_apply ha,p.given_apply hx,p.given_apply hy]
    rw [slice_eq (A := A) he]
    have hx' : slice A S y x = A x := propext (and_iff_left he)
    have hy' : slice A S y y = A y := propext (and_iff_left (fun _ _ => rfl))
    simp only [hx',hy']
    ring
  rw [p.given_out hx (fun hc => he (h.mp hc.2)),p.given_out hy (fun hc => he hc.2)]
  simp

theorem tower (hs : Full A S) (f : (I → X) → ℝ) :
    (p.given A).E (fun x => (p.given (slice A S x)).E f) = (p.given A).E f := by
  simp only [Dist.E,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [← mul_assoc,balance p hp hs _ y,mul_assoc]
  rw [← Finset.mul_sum,← Finset.sum_mul,Dist.one,one_mul]

end Marginal
end
end Cycles
