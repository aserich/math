module
public import Bethe.MarkovCylinder
public import Bethe.WordReroot

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W p q : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

variable {v : T.V} {i j : ℕ} {l : List ℕ} {A : Words}
open Numbering (turn turn_back turn_visit)

/-- Re-express a finite rooted subtree based at the adjacent root. -/
theorem turn_append (h : l ++ [j] ≠ [i]) (k : ℕ) :
    turn i k (l++[j]) = turn i k l ++ [j] := by
  cases l with
  | nil => have hn : j ≠ i := fun e => h (by rw [e];rfl)
           simp [turn,hn]
  | cons a r => by_cases he : a = i <;> simp [turn,he]

theorem turn_closed (ha : Closed A) (hi : [i] ∈ A) (k : ℕ) :
    Closed (A.image (turn i k)) := by
  intro l j hj
  obtain ⟨r,hr,he⟩ := mem_image.mp hj
  induction r using List.reverseRecOn with
  | nil =>
    have hl := congrArg List.dropLast he
    simp [turn] at hl
    exact mem_image.mpr ⟨_,hi,by simp [turn,← hl]⟩
  | append_singleton m a _ =>
    by_cases h : m++[a] = [i]
    · rw [h] at he; simp [turn] at he
    rw [turn_append h] at he
    have hl := congrArg List.dropLast he
    exact mem_image.mpr ⟨m,ha m a hr,by simpa using hl⟩

theorem turn_injective (hv : ∀ l ∈ A, T.visits v l) (i : ℕ) :
    Set.InjOn (turn i (T.back v i)) A := by
  intro l hl k hk he
  rw [← turn_back (i:=i) (hv _ hl),he,turn_back (hv _ hk)]

def factor (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (p : ℝ) (d : Coloring)
    (l : List ℕ) := Bethe.mass (given T c u v p d l) (d l)

theorem turn_factor (hi : i ∈ T.ports v) (hv : T.visits v l) (hl : l ≠ []) (hh : l ≠ [i])
    (d : Coloring) :
    factor T c u (T.move v i) q (d ∘ turn (T.back v i) i) (turn i (T.back v i) l) =
    factor T c u v p d l := by
  unfold factor
  rw [Function.comp_apply,turn_back hv]
  induction l using List.reverseRecOn with
  | nil => exact (hl rfl).elim
  | append_singleton m j _ =>
    have hm := ((T.visit_last v m j).mp hv).1
    rw [turn_append hh,given_last,given_last,(turn_visit hi hm).2,
      Function.comp_apply,turn_back hm]

theorem turn_pair (hc : 0 < c) (hi : i ∈ T.ports v) (hv : Matched T c x u v)
    (d : Coloring) :
    factor T c u (T.move v i) (x (T.move v i)) (d ∘ turn (T.back v i) i)
      (turn i (T.back v i) []) *
    factor T c u (T.move v i) (x (T.move v i)) (d ∘ turn (T.back v i) i)
      (turn i (T.back v i) [i]) =
    factor T c u v (x v) d [] * factor T c u v (x v) d [i] := by
  have hh := hv i hi
  have he : T.flip u (T.move v i) (T.back v i) = u v i := T.flip_flip u hi
  have hd := conditional hc (T.hw _ _) hh.flip (d [i]) (d [])
  rw [Fit.atom_flip] at hd
  rw [mul_comm]
  simp only [factor,turn,ite_true,Function.comp_apply]
  change Bethe.mass (x (T.move v i)) (d [i]) *
      Bethe.mass (step T c u (T.move v i) (T.back v i) (d [i])) (d []) =
    Bethe.mass (x v) (d []) * Bethe.mass (step T c u v i (d [])) (d [i])
  rw [step,he,T.same _ _ hi]
  exact hd.trans (conditional hc (T.hw _ _) hh _ _).symm

/-- Independence of the choice of root on finite connected subtrees,
including all leaves. Only the crossed edge changes orientation. -/
theorem turn_cylinder (hc : 0 < c) (hx : T.Trial c x)
    (hi : i ∈ T.ports v) (hv : Matched T c x u v)
    (ha : Closed A) (hl : ∀ l ∈ A, T.visits v l) (hh : [i] ∈ A) (d : Coloring) :
    law.real (pattern T c u (T.move v i) (x (T.move v i)) (A.image (turn i (T.back v i)))
        (d ∘ turn (T.back v i) i)) = law.real (pattern T c u v (x v) A d) := by
  have h₀ : [] ∈ A := ha [] i hh
  have h₁ : [i] ∈ A.erase [] := mem_erase.mpr ⟨by simp,hh⟩
  rw [cylinder_law _ _ _ hc _ (hx.unit hc _) (turn_closed ha hh _),
    cylinder_law _ _ _ hc _ (hx.unit hc _) ha,prod_image (turn_injective hl i)]
  let f := factor T c u v (x v) d
  let g := factor T c u (T.move v i) (x (T.move v i)) (d ∘ turn (T.back v i) i) ∘
    turn i (T.back v i)
  change ∏ l ∈ A, g l = ∏ l ∈ A, f l
  rw [← mul_prod_erase _ g h₀,← mul_prod_erase _ f h₀,← mul_prod_erase _ g h₁,
    ← mul_prod_erase _ f h₁,← mul_assoc,← mul_assoc]
  refine congrArg₂ (· * ·) (turn_pair hc hi hv d) ?_
  apply prod_congr rfl
  intro l h
  obtain ⟨h',hk⟩ := mem_erase.mp h
  obtain ⟨h'',hm⟩ := mem_erase.mp hk
  exact turn_factor hi (hl l hm) h'' h' d

end
end Bethe.Tree.Markov
