module
public import Selection.Mixture
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Divided differences for the nonnegative moments of a parity channel.
The formulas are valid at zero and at the endpoints of the channel segment. -/
@[expose] public section
open Real Selection MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

def geom : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x, y => x ^ n + y * geom n x y

theorem geom_sub (n : ℕ) (x y : ℝ) :
    y^n - x^n = (y-x) * geom n x y := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,pow_succ]
    linear_combination y * ih

theorem geom_diag (n : ℕ) (x : ℝ) :
    geom n x x = n * x ^ (n-1) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,ih,Nat.cast_succ,Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ j => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem geom_bounds (n : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : geom n x y ∈ Set.Icc (0:ℝ) (n:ℝ) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,Nat.cast_succ]
    exact ⟨add_nonneg (pow_nonneg hx.1 _) (mul_nonneg hy.1 ih.1),
      (add_le_add (pow_le_one₀ hx.1 hx.2)
        ((mul_le_of_le_one_left ih.1 hy.2).trans ih.2)).trans_eq (add_comm _ _)⟩

theorem geom_ct {X : Type} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (n : ℕ) :
    Continuous (fun t => geom n (x t) (y t)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (hx.pow n).add (hy.mul ih)

def chord {Q : Type} [Fintype Q] (p : Selection.Dist Q) (x y : Trial Q) (s : ℝ) : Trial Q :=
  lawOf p (fun f => (1-s) * av x f + s * av y f)

theorem chord_eval {Q : Type} [Fintype Q] (p : Selection.Dist Q) (x y : Trial Q)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {f : Selection.Dist Q → ℝ} (hf : Continuous f) :
    av (chord p x y s) f = (1-s) * av x f + s * av y f := by
  apply av_lawOf p _ hf
  constructor
  · intro f g h g'
    simp only [av_add _ h g']; ring
  · intro c f _hf
    simp only [av_left]; ring
  · intro f g hf hg h
    exact add_le_add (mul_le_mul_of_nonneg_left (av_mono _ hf hg h) (sub_nonneg.mpr hs.2))
        (mul_le_mul_of_nonneg_left (av_mono _ hf hg h) hs.1)
  · simp [av_const]

@[simp] theorem chord_left {Q : Type} [Fintype Q] (p : Selection.Dist Q) (x y : Trial Q) :
    chord p x y 0 = x := by
  apply av_ext
  intro f hf
  rw [chord_eval p x y (by simp : (0:ℝ) ∈ Set.Icc 0 1) hf]
  ring

@[simp] theorem chord_right {Q : Type} [Fintype Q] (p : Selection.Dist Q) (x y : Trial Q) :
    chord p x y 1 = y := by
  apply av_ext
  intro f hf
  rw [chord_eval p x y (by simp : (1:ℝ) ∈ Set.Icc 0 1) hf]
  ring

theorem chord_ct {Q : Type} [Fintype Q] (p : Selection.Dist Q) (x y : Trial Q) :
    ContinuousOn (chord p x y) (Set.Icc (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply law_ct
  intro f hf
  change Continuous (fun t : Set.Icc (0:ℝ) 1 => av (chord p x y t) f)
  rw [funext (fun t : Set.Icc (0:ℝ) 1 => chord_eval p x y t.property hf)]
  fun_prop

end Codes.Density

