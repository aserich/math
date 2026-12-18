module
public import Cycles.Grid

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y]

namespace Dist

theorem transfer (p : Dist X) (q : Dist Y) (e : X ≃ Y) (h : ∀ x, p x = q (e x))
    (f : Y → ℝ) : p.E (fun x => f (e x)) = q.E f := by
  unfold E
  rw [← e.sum_comp (fun y => q y * f y)]
  exact sum_congr rfl (fun i _ => by rw [h])

variable [Fintype I] [DecidableEq I]

def iid (p : Dist X) (I : Type) [Fintype I] [DecidableEq I] : Dist (I → X) :=
  ⟨fun x => ∏ i, p (x i), fun _ => prod_nonneg fun _ _ => nn p _,by
    have h := Fintype.prod_sum (κ := fun _ : I => X) (fun _ x => p x)
    rw [← h]
    simp⟩

theorem iid_apply (p : Dist X) (x : I → X) : p.iid I x = ∏ i, p (x i) := rfl

def switch (i : I) (z : (I → X) × X) := (Function.update z.1 i z.2,z.1 i)

omit [Fintype X] [Fintype I] in
theorem switch_switch (i : I) : Function.Involutive (switch (X := X) i) := by
  intro z
  simp [switch]

theorem resample (p : Dist X) (i : I) (f : (I → X) → ℝ) :
    (p.iid I).E (fun u => p.E (fun t => f (Function.update u i t))) = (p.iid I).E f := by
  let e := (switch_switch (X := X) i).toPerm
  have eqw (z : (I → X) × X) :
      (p.iid I |>.prod p) z = (p.iid I |>.prod p) (e z) := by
    change (∏ j, p (z.1 j)) * p z.2 =
      (∏ j, p (Function.update z.1 i z.2 j)) * p (z.1 i)
    rw [← prod_erase_mul _ _ (mem_univ i),
      ← prod_erase_mul _ (fun j => p (Function.update z.1 i z.2 j)) (mem_univ i)]
    have hd : ∏ j ∈ univ.erase i, p (Function.update z.1 i z.2 j) =
        ∏ j ∈ univ.erase i, p (z.1 j) := prod_congr rfl
        (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
    rw [hd,Function.update_self,mul_right_comm]
  have h := transfer _ _ e eqw (fun z => f z.1)
  rw [prod_E,prod_E] at h
  simp only [const] at h
  exact h

theorem permute (p : Dist X) (e : Equiv.Perm I) (f : (I → X) → ℝ) :
    (p.iid I).E (fun u => f (u ∘ e)) = (p.iid I).E f := by
  let a : Equiv.Perm (I → X) := ⟨fun u => u ∘ e, fun u => u ∘ e.symm,
    fun u => by ext i; simp,fun u => by ext i; simp⟩
  exact transfer _ _ a (fun u => (Equiv.prod_comp e (fun i => p (u i))).symm) f

end Dist

omit [Fintype X] in
def patch (s : Finset I) (u v : I → X) (i : I) := if i ∈ s then u i else v i

omit [Fintype X] in
@[simp] theorem patch_in {s : Finset I} {i : I} (h : i ∈ s) (u v : I → X) :
    patch s u v i = u i := ite_eq_left h

omit [Fintype X] in
@[simp] theorem patch_out {s : Finset I} {i : I} (h : i ∉ s) (u v : I → X) :
    patch s u v i = v i := ite_eq_right h

omit [Fintype X] in
theorem patch_swap (s : Finset I) :
    Function.Involutive (fun z : (I → X) × (I → X) => (patch s z.1 z.2,patch s z.2 z.1)) := by
  intro z
  refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i ∈ s <;> simp [patch,hi]

variable [Fintype I] [DecidableEq I]

theorem Dist.mix (p : Dist X) (s : Finset I) (f : (I → X) → ℝ) :
    (p.iid I).E (fun u => (p.iid I).E (fun v => f (patch s u v))) = (p.iid I).E f := by
  let e := (patch_swap (X := X) s).toPerm
  let d := p.iid I
  have eqw (z : (I → X) × (I → X)) : d.prod d z = d.prod d (e z) := by
    change (∏ i, p (z.1 i)) * (∏ i, p (z.2 i)) =
      (∏ i, p (patch s z.1 z.2 i)) * (∏ i, p (patch s z.2 z.1 i))
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => by by_cases h : i ∈ s <;> simp [patch,h,mul_comm])
  have h := Dist.transfer _ _ e eqw (fun z => f z.1)
  rw [Dist.prod_E,Dist.prod_E] at h
  simp only [Dist.const] at h
  exact h

end
end Cycles
