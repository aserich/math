module

public import Capacity.Projection
public import Capacity.Dominance

/-! Conditional mutual information for a set of senders. Resampling
the unknown coordinates makes separate input maps transparent. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace FD

theorem fibre_unique {A B : Type} [Fintype A] [Fintype B] (p : FD A) (s : A → B)
    (k : B → FD A) (hs : ∀ b a, 0 < k b a → s a = b)
    (hp : (p.map s).bind k = p) {b : B} (hb : 0 < p.map s b) :
    p.fibre s b = k b := by
  classical
  ext a
  apply mul_left_cancel₀ hb.ne'
  rw [show p.map s b * p.fibre s b a = p a * FD.pure (s a) b from p.bayes _ _ _,pure_apply]
  by_cases h : s a = b
  · rw [ite_eq_left h,mul_one]
    have he := congrArg (fun q ↦ q.mass a) hp
    refine he.symm.trans ?_
    rw [bind_apply,E,sum_eq_single b]
    · intro u _ hu
      have hh := (k u).nn a
      rw [show k u a = 0 from le_antisymm (not_lt.mp fun ht ↦ hu ((hs u a ht).symm.trans h)) hh,
        mul_zero]
    simp
  have hn : k b a = 0 := le_antisymm (not_lt.mp fun ht ↦ h (hs b a ht)) ((k b).nn a)
  rw [ite_eq_right h,hn,mul_zero,mul_zero]

end FD

namespace MAC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X V : ι → Type}
  [∀ i,Fintype (X i)] [∀ i,Fintype (V i)]

abbrev Input {ι : Type} (X : ι → Type) := (i : ι) → X i
abbrev Product {ι : Type} (X : ι → Type) [∀ i,Fintype (X i)] := ∀ i,FD (X i)
abbrev Rest (X : ι → Type) (S : Finset ι) := (i : {j // j ∉ S}) → X i.val

def other (S : Finset ι) (x : Input X) : Rest X S := fun i ↦ x i
def fill (S : Finset ι) (r : Rest X S) (x : Input X) : Input X :=
  fun i ↦ if hi : i ∈ S then x i else r ⟨i,hi⟩

def replace (S : Finset ι) (u v : Input X) : Input X :=
  fun i ↦ if i ∈ S then v i else u i

omit [Fintype ι] [∀ i,Fintype (X i)] in
theorem fill_other (S : Finset ι) (u v : Input X) :
    fill S (other S u) v = replace S u v := by
  funext i
  by_cases h : i ∈ S <;> simp [fill,other,replace,h]

omit [Fintype ι] [∀ i,Fintype (X i)] in
theorem other_fill (S : Finset ι) (r : Rest X S) (v : Input X) :
    other S (fill S r v) = r := by
  funext i
  simp [other,fill,i.property]

def cut (W : Ch (Input X)) (p : Product X) (S : Finset ι) :=
  W.gain (FD.pi p) (Ch.see (other S))

variable (W : Ch (Input X)) (p : Product X) (S : Finset ι)

theorem resample :
    ((FD.pi p).map (other S)).bind (fun r ↦ (FD.pi p).map (fill S r)) = FD.pi p := by
  apply FD.ext_prod
  intro f
  let a := fun i (v : X i) ↦ if i ∈ S then (1:ℝ) else f i v
  let b := fun i (v : X i) ↦ if i ∈ S then f i v else 1
  have h (u v : Input X) : (∏ i,f i (replace S u v i)) =
      (∏ i,a i (u i))*(∏ i,b i (v i)) := by
    rw [← prod_mul_distrib]
    apply Fintype.prod_congr
    intro i
    by_cases hi : i ∈ S <;> simp [a,b,replace,hi]
  simp only [FD.bind_E,FD.map_E,fill_other,h,FD.mul_left,FD.mul_right,FD.pi_E_prod]
  rw [← prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun i ↦ by by_cases hi : i ∈ S <;> simp [a,b,hi]

theorem fibre (u : Input X) (hu : 0 < FD.pi p u) :
    (FD.pi p).fibre (other S) (other S u) = (FD.pi p).map (replace S u) := by
  refine (FD.fibre_unique (FD.pi p) (other S) (fun r ↦ (FD.pi p).map (fill S r)) ?_
    (resample p S) ((FD.pi p).map_pos _ u hu)).trans ?_
  · intro r a ha
    classical
    by_contra he
    have hz : (FD.pi p).map (fill S r) a = 0 := by
      rw [FD.map_apply]
      apply sum_eq_zero
      exact fun v _ ↦ ite_eq_right (fun h : fill S r v = a ↦ he (h ▸ other_fill S r v))
    exact ha.ne' hz
  exact congrArg ((FD.pi p).map) (funext (fill_other S u))

theorem cut_formula :
    cut W p S = (FD.pi p).E fun u ↦ (FD.pi p).pay (fun v ↦ W.law (replace S u v)) := by
  rw [cut,Ch.gain_post]
  change ((FD.pi p).map (other S)).E (fun b ↦
    W.info ((FD.pi p).fibre (other S) b)) = _
  rw [FD.map_E]
  apply FD.agree_pos
  intro u hu
  rw [fibre p S u hu,Ch.info]
  exact (FD.pay_map (FD.pi p) (replace S u) W.law).symm

theorem cut_nn : 0 ≤ cut W p S := Ch.gain_nonneg _ _ _

theorem cut_input (q : Product X) {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1)
    (h : ∀ u,a*FD.pi p u ≤ FD.pi q u) :
    a*cut W p S ≤ cut W q S := Ch.gain_input _ _ _ _ ha h

def applyEach (f : ∀ i,V i → X i) (x : Input V) : Input X := fun i ↦ f i (x i)

theorem cut_map (q : Product V) (f : ∀ i,V i → X i) :
    cut (Ch.pull (applyEach f) W) q S = cut W (fun i ↦ (q i).map (f i)) S := by
  have he (u v : Input V) : applyEach f (replace S u v) =
      replace S (applyEach f u) (applyEach f v) := by
    funext i
    by_cases h : i ∈ S <;> simp [replace,applyEach,h]
  rw [cut_formula,cut_formula,← FD.pi_map q f,FD.map_E]
  apply FD.agree
  intro u
  change (FD.pi q).pay (fun v ↦ W.law (applyEach f (replace S u v))) =
    ((FD.pi q).map (applyEach f)).pay _
  rw [← FD.pay_map]
  simp only [he]
  rfl

end MAC
end
end Capacity

