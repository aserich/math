module
public import Bethe.Independent

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {A : Type} {i j k d : ℕ}

def skip (i j : ℕ) := if j < i then j else j+1
def index (i j : ℕ) := if j < i then j else j-1

theorem skip_ne (i j : ℕ) : skip i j ≠ i := by unfold skip;split <;> omega
@[simp] theorem index_skip (i j : ℕ) : index i (skip i j) = j := by
  unfold skip index;split_ifs <;> omega
theorem skip_index (h : j ≠ i) : skip i (index i j) = j := by
  unfold skip index;split_ifs <;> omega

theorem skip_inj (i : ℕ) : Function.Injective (skip i) :=
  (show Function.LeftInverse (index i) (skip i) from index_skip i).injective

theorem skip_mem (h : i < d) : skip i j ∈ (range d).erase i ↔ j ∈ range (d-1) := by
  simp only [mem_erase,mem_range,skip]
  split <;> omega

theorem index_mem (h : i < d) (hj : j ∈ (range d).erase i) : index i j ∈ range (d-1) := by
  rwa [← skip_mem h, skip_index (mem_erase.mp hj).1]

theorem sum_skip {M : Type*} [AddCommMonoid M] (h : i < d) (f : ℕ → M) :
    ∑ j ∈ (range d).erase i, f j = ∑ j ∈ range (d-1), f (skip i j) := by
  symm
  exact sum_bij' (fun j _ => skip i j) (fun j _ => index i j)
    (fun _ hj => (skip_mem h).mpr hj) (fun _ hj => index_mem h hj)
    (fun j _ => index_skip i j) (fun _ hj => skip_index (mem_erase.mp hj).1) (fun _ _ => rfl)

def splice (i : ℕ) (u : A) (z : ℕ → A) (j : ℕ) := if j = i then u else z (index i j)

@[simp] theorem splice_hit (i : ℕ) (u : A) (z : ℕ → A) : splice i u z i = u := by simp [splice]
@[simp] theorem splice_miss (i : ℕ) (u : A) (z : ℕ → A) (j : ℕ) :
    splice i u z (skip i j) = z j := by simp [splice,skip_ne]

theorem splice_restore (i : ℕ) (z : ℕ → A) : splice i (z i) (z ∘ skip i) = z := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [splice,h,skip_index h]

variable [MeasurableSpace A]

theorem msplice (i : ℕ) :
    Measurable (fun z : A × (ℕ → A) => splice i z.1 z.2) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst j; simp only [splice_hit];exact measurable_fst
  simp only [splice,ite_eq_right h]
  exact (measurable_pi_apply _).comp measurable_snd

def remove (A : Type) [MeasurableSpace A] (i : ℕ) : (ℕ → A) ≃ᵐ A × (ℕ → A) where
  toFun z := (z i,z ∘ skip i)
  invFun z := splice i z.1 z.2
  left_inv := splice_restore i
  right_inv := by intro z;exact Prod.ext (splice_hit ..) (funext fun j => splice_miss ..)
  measurable_toFun := (measurable_pi_apply i).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (skip i j))
  measurable_invFun := msplice i

theorem plant (μ : Measure A) [IsProbabilityMeasure μ] (i : ℕ) :
    MeasurePreserving (fun z : A × (ℕ → A) => splice i z.1 z.2)
      (μ.prod (copies ℕ μ)) (copies ℕ μ) :=
  MeasurePreserving.symm (remove A i) (split μ i (skip_ne i) (skip_inj i))

end
end Bethe.GW
