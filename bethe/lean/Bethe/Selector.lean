module
public import Bethe.Collision

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n m r i j R s d k : ℕ} {v : T.V}
    {a b c W t δ ε p q : ℝ} (L : T.Timing)

def selector (T : Tree) (c : ℝ) : T.V → ℝ :=
  if h : ∃ F : ℕ → Rule c, T.Greatest c (Rule.limit F T)
  then Rule.limit h.choose T else fun _ => 1

theorem selector_greatest (hc : 0 < c) (hW : T.Bounded W) :
    T.Greatest c (T.selector c) := by
  obtain ⟨F,hh⟩ := deterministic hc hW
  have he : ∃ F : ℕ → Rule c, T.Greatest c (Rule.limit F T) :=
    ⟨F,(hh T (.refl T) hW).1⟩
  rw [selector,dite_eq_left he]
  exact he.choose_spec

theorem selector_equal {u : T.V} (c : ℝ)
    (h : ∀ P r, T.code P r v = T.code P r u) :
    T.selector c v = T.selector c u := by
  unfold selector
  split
  next he =>
    let F := he.choose
    let x n := (F n).run T
    have hh (n k : ℕ) : block (T:=T) x n k v = block (T:=T) x n k u := by
      induction k generalizing n with
      | zero => exact (F n).agree (h _ _)
      | succ k ih =>
        rw [block_succ,Pi.sup_apply,Pi.sup_apply,ih]
        exact congrArg (· ⊔ _) ((F n).agree (h _ _))
    exact iInf_congr fun n => iSup_congr fun k => hh n k
  rfl

namespace Omit

def win (A : T.Omit N) (c W : ℝ) : T.V → ℝ := (A.net c W).selector c

theorem win_max (A : T.Omit N) (hc : 0 < c) (hW : T.Bounded W) :
    (A.net c W).Greatest c (A.win c W) :=
  selector_greatest hc (A.bounded hW c)

theorem win_trial (A : T.Omit N) (hc : 0 < c) (hW : T.Bounded W) :
    T.Trial c (A.win c W) := A.original (A.win_max hc hW).1.1

def message (A : T.Omit N) (c W : ℝ) := A.out c W (A.win c W)

def fieldSum (A : T.Omit N) (c W : ℝ) :=
  ∫ v, A.depth c W (A.win c W) v ∂T.μ

def limitField (T : Tree) (c W : ℝ) :=
  ∫ v, W + T.degree v*toll c W ∂T.μ

theorem limit_int (hf : T.FiniteMean) (c W : ℝ) :
    Integrable (fun v => W + T.degree v*toll c W) T.μ :=
  (integrable_const _).add ((show Integrable
    (fun v => (T.degree v:ℝ)) T.μ from hf).mul_const _)

theorem field_bound (A : T.Omit N) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    |A.fieldSum c W| ≤ limitField T c W := by
  rw [fieldSum,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (limit_int hf c W) (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs];exact A.depth_abs hc hW _ _)

def gap (A B : T.Omit N) (c W : ℝ) (v : T.V) (i : ℕ) :=
  if (A.switched B).use v i then A.change B c W (A.win c W) (B.win c W) v i else 0

def drift (A B : T.Omit N) (c W : ℝ) := ∫ v, T.star (A.gap B c W) v ∂T.μ

variable {A B : T.Omit N}
theorem progress (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    Propagation (A.switched B) (A.change B c W (A.win c W) (B.win c W))
      (B.depth c W (B.win c W) - A.depth c W (A.win c W)) :=
  propagates hab hc hW hf (A.win_max hc hW).1 (B.win_max hc hW)

theorem gap_m (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.Messages (A.gap B c W) :=
  fun i => Measurable.ite ((A.switched B).test i) ((progress hab hc hW hf).meas i) measurable_const

theorem gap_unit (A B : T.Omit N) (c W : ℝ) (v : T.V) (i : ℕ) : UnitProb (A.gap B c W v i) := by
  unfold gap;split
  · exact ⟨le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem gap_int (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    Integrable (T.star (A.gap B c W)) T.μ :=
  T.star_int hf (gap_m hab hc hW hf) (fun v i _ =>
    (abs_of_nonneg (A.gap_unit B c W v i).1).trans_le (A.gap_unit B c W v i).2)

end Omit
end
end Bethe.Tree
