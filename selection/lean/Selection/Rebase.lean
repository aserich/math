module
public import Selection.Principle

@[expose] public section
namespace Selection
noncomputable section

/- In entropy units C is the prior entropy less the local conditional
   divergence. A is the conditional divergence at the factors and K x
   is the total conditional divergence of the incoming tests at x. -/
namespace Bethe
variable {X : Type*} {R : X → X → Prop} {B : X → X} {J F H : X → ℝ} {D : X → X → ℝ}

/-- The two inequalities are invariant under the change of normalization.
    The site and the incidence term must use the same function K. -/
theorem rebase (l : Bethe R B J F H D) (C A : ℝ) (K : X → ℝ) :
    Bethe R B (fun x => J x + C - A) (fun x => F x + C - K x)
      (fun x => H x - A) (fun x y => D x y - K x) where
  identity x := by rw [l.identity];ring
  factor := by intro x y h; linarith [l.factor h]
  site := by intro x y h; linarith [l.site h]

/-- G is site entropy, I is joint factor information and U is total
    single-input information. Each remainder has its own sign. -/
theorem information (l : Bethe R B J F H D) (C A : ℝ) (K : X → ℝ)
    {x y : X} (he : y = B x) (h : R x y ∨ R y x) :
    let G := fun z => F z + C - K z
    let I := fun z => A - H z
    let U := fun z w => K z - D z w
    let S := fun z => G z - I z + U z z
    let a := I x - I y - U x x + U x y
    let b := G y - G x - U x y + U y y
    (∀ z, S z = J z + C - A) ∧ 0 ≤ a ∧ 0 ≤ b ∧ S y - S x = a+b := by
  dsimp only
  refine ⟨fun z => ?_,?_,?_,?_⟩
  · rw [l.identity];ring
  · linarith [l.factor h]
  · have hs := l.site h
    rw [← he] at hs
    linarith
  ring

end Bethe

end
end Selection

