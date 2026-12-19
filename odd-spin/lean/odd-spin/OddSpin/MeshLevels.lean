module

public import OddSpin.Mechanism

@[expose] public section
open MeasureTheory
namespace OddSpin.Mesh
open OneStep
noncomputable section

/-!
# Arbitrary finite meshes

The state can store the entire path. At each level each mark independently
takes one transition. The external disorder is unchanged during this
backward recursion, so there is no accidental annealing of the signs.
The final positive mesh level is evaluated by the one-step integrals.
A depth-zero mark uses a deterministic last level.
-/

structure Level (Ω : Type) [MeasurableSpace Ω] where
  exponent : ℝ
  pos : 0 < exponent
  Seed : Type
  [meas : MeasurableSpace Seed]
  law : Measure Seed
  [prob : IsProbabilityMeasure law]
  step : Ω → Seed → Ω
  meas_step : Measurable (Function.uncurry step)

attribute [instance] Level.meas Level.prob

variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]

@[fun_prop] lemma Level.meas_update (L : Level Ω)
    {w : A → Ω} {s : A → L.Seed} (hw : Measurable w) (hs : Measurable s) :
    Measurable (fun i => L.step (w i) (s i)) :=
  L.meas_step.comp (hw.prodMk hs)

def Level.iid (k : ℕ) (L : Level Ω) : Level (Fin k → Ω) where
  exponent := L.exponent
  pos := L.pos
  Seed := Fin k → L.Seed
  law := Measure.pi fun _ => L.law
  step := fun w s i => L.step (w i) (s i)
  meas_step := by
    change Measurable (fun p : (Fin k → Ω) × (Fin k → L.Seed) =>
      fun i => L.step (p.1 i) (p.2 i))
    exact measurable_pi_iff.mpr fun _ => by fun_prop

def Level.site (n : ℕ) (L : Level Ω) :
    Level ((Ω × Ω) × (Fin n → Ω)) where
  exponent := L.exponent
  pos := L.pos
  Seed := (L.Seed × L.Seed) × (Fin n → L.Seed)
  law := (L.law.prod L.law).prod (Measure.pi fun _ => L.law)
  step w s := ((L.step w.1.1 s.1.1,L.step w.1.2 s.1.2),fun i => L.step (w.2 i) (s.2 i))
  meas_step := by
    change Measurable (fun p : ((Ω × Ω) × (Fin n → Ω)) × ((L.Seed × L.Seed) × (Fin n → L.Seed)) =>
      ((L.step p.1.1.1 p.2.1.1,L.step p.1.1.2 p.2.1.2),fun i => L.step (p.1.2 i) (p.2.2 i)))
    apply Measurable.prodMk
    · exact Measurable.prodMk (by fun_prop) (by fun_prop)
    · exact measurable_pi_iff.mpr fun _ => by fun_prop

def back : List (Level Ω) → (Ω → ℝ) → Ω → ℝ
  | [], f => f
  | L :: ls, f => fun w =>
    Real.log (∫ s, Real.exp (L.exponent * back ls f (L.step w s)) ∂L.law) / L.exponent

lemma back_meas (ls : List (Level Ω)) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (back ls f) := by
  induction ls with
  | nil => exact hf
  | cons L ls ih =>
    rw [back]
    exact ((meas_int (by fun_prop)).log).div_const _

lemma back_mem (ls : List (Level Ω)) {f : Ω → ℝ} (hf : Measurable f)
    {x y : ℝ} (h : ∀ w, f w ∈ Set.Icc x y) (w : Ω) :
    back ls f w ∈ Set.Icc x y := by
  induction ls generalizing w with
  | nil => exact h w
  | cons L ls ih =>
    have hm := back_meas ls hf
    have hi := int_mem L.law
      (f := fun s => Real.exp (L.exponent * back ls f (L.step w s)))
      (x := Real.exp (L.exponent * x)) (y := Real.exp (L.exponent * y))
      (by fun_prop) (fun s =>
        ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih _).1 L.pos.le),
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih _).2 L.pos.le)⟩)
    have he := log_mem (Real.exp_pos _) hi
    rw [Real.log_exp,Real.log_exp] at he
    rw [back]
    exact ⟨(le_div_iff₀ L.pos).mpr (by rw [mul_comm];exact he.1),
      (div_le_iff₀ L.pos).mpr (by rw [mul_comm y];exact he.2)⟩

/-- The final seeds are the ones in Base. The same list of levels
is shared by all independent copies of this mark. -/
structure Trial where
  Root : Type
  Leaf : Type
  [rspace : MeasurableSpace Root]
  [lspace : MeasurableSpace Leaf]
  base : Base Root Leaf
  tilt : Tilt Root Leaf
  earlier : List (Level Root)
  m : ℝ
  interior : m ∈ Set.Ioo (0:ℝ) 1
  order : ((earlier.map Level.exponent) ++ [m]).Pairwise (· < ·)

attribute [instance] Trial.rspace Trial.lspace

def one (X : Base Ω A) (t : Tilt Ω A) {m : ℝ} (hm : m ∈ Set.Ioo (0:ℝ) 1) : Trial where
  Root := Ω
  Leaf := A
  base := X
  tilt := t
  earlier := []
  m := m
  interior := hm
  order := by simp

end
end OddSpin.Mesh
