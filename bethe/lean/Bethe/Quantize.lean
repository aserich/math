module
public import Bethe.Uniform

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {W δ : ℝ} {P : Paint} {Q : Palette}

/-- The diameter condition need only hold on the range of the marks. -/
def Paint.Fine (P : Paint) (W δ : ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) W, ∀ y ∈ Set.Icc (0:ℝ) W, P.mark x = P.mark y → |x-y| < δ

theorem fine_exists (W : ℝ) (hδ : 0 < δ) : ∃ P : Paint, P.Fine W δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hn : (0:ℝ) < N := (by positivity : (0:ℝ) < 1/δ).trans hN
  let g (x : ℝ) := min ⌊W*N⌋₊ ⌊x*N⌋₊
  have hm : Measurable g := measurable_const.min (measurable_id.mul_const (N:ℝ)).nat_floor
  have hs : (Set.range g).Finite := (Set.finite_Iic ⌊W*N⌋₊).subset (by
    rintro _ ⟨x,rfl⟩;exact min_le_left ⌊W*N⌋₊ ⌊x*N⌋₊)
  refine ⟨⟨g,hm,hs⟩,?_⟩
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) W) :
      (g x:ℝ) ≤ x*N ∧ x*N < (g x:ℝ)+1 := by
    rw [show g x = ⌊x*N⌋₊ from min_eq_right
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hx.2 hn.le))]
    exact ⟨Nat.floor_le (mul_nonneg hx.1 hn.le),Nat.lt_floor_add_one _⟩
  intro x hx y hy h
  change g x = g y at h
  have h1 := he x hx
  rw [h] at h1
  have h2 := he y hy
  have hl := (div_lt_iff₀ hδ).mp hN
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_right _ hn.le <;> nlinarith only [hl,h1.1,h1.2,h2.1,h2.2]

def Palette.eval (Q : Palette) (x : ℝ) := Q.read (Q.mark x)

structure Palette.Mesh (Q : Palette) (W δ : ℝ) : Prop where
  bounds : ∀ i, Q.read i ∈ Set.Icc (0:ℝ) W
  same : ∀ x ∈ Set.Icc (0:ℝ) W, Q.mark (Q.eval x) = Q.mark x
  near : ∀ x ∈ Set.Icc (0:ℝ) W, |x-Q.eval x| < δ

theorem Paint.Fine.extend (h : P.Fine W δ) (hW : 0 ≤ W) :
    ∃ Q : Palette, Q.toPaint = P ∧ Q.Mesh W δ := by
  let F (i : ℕ) := {x : ℝ | x ∈ Set.Icc (0:ℝ) W ∧ P.mark x = i}
  let g (i : ℕ) := if ht : (F i).Nonempty then ht.choose else 0
  have hg (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) W) : g (P.mark x) ∈ F (P.mark x) := by
    have ht : (F (P.mark x)).Nonempty := ⟨x,hx,rfl⟩
    rw [show g _ = _ from dite_eq_left ht]
    exact ht.choose_spec
  refine ⟨⟨P,g⟩,rfl,?_,fun x hx => (hg x hx).2,fun x hx =>
    h _ hx _ (hg x hx).1 (hg x hx).2.symm⟩
  intro i
  by_cases ht : (F i).Nonempty
  · change g i ∈ _
    simp only [g,dite_eq_left ht];exact ht.choose_spec.1
  change g i ∈ _
  simp only [g,dite_eq_right ht];exact ⟨le_rfl,hW⟩

theorem Palette.meas_eval (Q : Palette) : Measurable Q.eval := meas_discrete Q.read Q.meas

namespace Tree
variable {T : Tree} {d r : ℕ}

def snap (T : Tree) (hm : Q.Mesh W δ) : Tree :=
  T.change Q.eval Q.eval Q.meas_eval Q.meas_eval (fun _ _ => (hm.bounds _).1)
    (fun _ _ => (hm.bounds _).1)

theorem snap_bounded (T : Tree) (hm : Q.Mesh W δ) : (T.snap hm).Bounded W :=
  ⟨(hm.bounds 0).1.trans (hm.bounds 0).2,fun _ => (hm.bounds _).2,fun _ _ => (hm.bounds _).2⟩

theorem snap_exact (hW : T.Bounded W) (hm : Q.Mesh W δ) : (T.snap hm).Exact Q :=
  ⟨fun v => congrArg Q.read (hm.same _ ⟨T.hb v,hW.2.1 v⟩),
    fun v i => congrArg Q.read (hm.same _ ⟨T.hw v i,hW.2.2 v i⟩)⟩

theorem snap_code (hW : T.Bounded W) (hm : Q.Mesh W δ) (r : ℕ) (v : T.V) :
    (T.snap hm).code Q.toPaint r v = T.code Q.toPaint r v := by
  induction r generalizing v with
  | zero => exact congrArg number (Prod.ext (hm.same _ ⟨T.hb v,hW.2.1 v⟩) rfl)
  | succ r ih =>
    exact code_intro (ih _) (Equiv.refl _) (fun i => hm.same _ ⟨T.hw v i.val,hW.2.2 v i.val⟩)
      (fun _ => ih _)

end Tree
end
end Bethe
