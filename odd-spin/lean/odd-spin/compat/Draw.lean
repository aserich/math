-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FrameField

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}

/-- b slots per spin. Each may carry a physical factor with probability
r or a unary factor with probability (p+1)r. -/
structure Rate (p : ℕ) where
  r : ℝ
  positive : 0 < r
  max : (p+1:ℝ)*r ≤ 1

abbrev Rate.u (R : Rate p) := (p+1:ℝ)*R.r

lemma Rate.u_pos (R : Rate p) : 0 < R.u :=
  mul_pos (by positivity) R.positive

lemma Rate.r_le (R : Rate p) : R.r ≤ 1 := by
  nlinarith [R.max, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) R.positive.le]

def toss (r : ℝ) (hr : 0 < r) (hs : r ≤ 1) : FiniteLaw Bool where
  weight b := if b then r else 1-r
  nonneg b := by split <;> linarith
  total := by simp

abbrev Draw (κ : Type) (N p : ℕ) := Bool × Bool × κ × (Fin (p+1) → Site N) × Site N

def drawLaw (R : Rate p) (N : ℕ) : FiniteLaw (Draw κ N p) :=
  (toss R.r R.positive R.r_le).bind fun _ =>
    (toss R.u R.u_pos R.max).bind fun _ =>
      FiniteLaw.uniform.bind fun _ => FiniteLaw.uniform.bind fun _ => FiniteLaw.uniform

def Draw.real (d : Draw κ N p) := d.1
def Draw.lit (d : Draw κ N p) := d.2.1
def Draw.sign (d : Draw κ N p) := d.2.2.1
def Draw.edge (d : Draw κ N p) := d.2.2.2.1
def Draw.site (d : Draw κ N p) := d.2.2.2.2

lemma toss_mean (r : ℝ) (h : 0 < r) (h' : r ≤ 1) (f : Bool → ℝ) :
    (toss r h h').expect f = r * f true + (1-r) * f false := by
  simp [FiniteLaw.expect,toss]

lemma real_mean (R : Rate p) (g : κ → (Fin (p+1) → Site N) → ℝ) (a : ℝ) :
    (drawLaw R N).expect (fun d => if d.real then g d.sign d.edge else a) - a =
      R.r*(coinMean (fun e => FiniteLaw.uniform.expect (g e)) - a) := by
  simp only [drawLaw, Draw.real, Draw.sign, Draw.edge, FiniteLaw.expect_bind]
  rw [toss_mean]
  simp only [Bool.false_eq_true,ite_true,ite_false,FiniteLaw.expect_const,coin_mean]
  ring

lemma lit_mean (R : Rate p) (g : κ → Site N → ℝ) (a : ℝ) :
    (drawLaw R N).expect (fun d => if d.lit then g d.sign d.site else a) - a =
      R.u*(coinMean (fun e => FiniteLaw.uniform.expect (g e)) - a) := by
  simp only [drawLaw, Draw.lit, Draw.sign, Draw.site, FiniteLaw.expect_bind]
  simp only [toss_mean]
  simp only [Bool.false_eq_true,ite_true,ite_false,FiniteLaw.expect_const,coin_mean]
  ring

abbrev Supply (κ : Type) (N b p : ℕ) := Stock N b (Draw κ N p)

/-- A state is a finite spin tower and an energy depending on a supply
of independent slots. Each transition below leaves every old slot intact. -/
structure State (κ : Type) (L N b p : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  T : KernelTower Ω (L+1)
  V : Site N → FinitePath Ω (L+1) → Spin
  H : Supply κ N b p → FinitePath Ω (L+1) → ℝ
  sees : ∀ i, Both L T (V i)

attribute [instance] State.finite

abbrev State.frame (S : State κ L N b p) (R : Rate p) : Frame L N where
  Ω := S.Ω
  β := Fin b → Draw κ N p
  tower := S.T
  spinAt := S.V
  law := FiniteLaw.pi (fun _ => drawLaw R N)
  H := S.H
  sees := S.sees

def Vacant (S : State κ L N b p) (i : Cell N b) :=
  ∀ z d, S.H (refill z i d) = S.H z

def physicalCost (S : State κ L N b p) (d : Draw κ N p) (F : Table κ p)
    (w : FinitePath S.Ω (L+1)) :=
  if d.real then F d.sign (fun j => S.V (d.edge j) w) else 0

def attach (S : State κ L N b p) (i : Cell N b) (F : Table κ p) : State κ L N b p where
  Ω := S.Ω
  T := S.T
  V := S.V
  H z w := S.H z w + physicalCost S (fetch z i) F w
  sees := S.sees

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

