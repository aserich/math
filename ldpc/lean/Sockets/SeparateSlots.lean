module
public import Sockets.Offset

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {k d m : ℕ} {a b c h A B : ℝ} {w : Fin k → Fin m}
  {i : Fin m} {j : Fin k} {f g : Config Q k → ℝ} {W : Fin m → Config Q k → ℝ}
  {D : Fin m → Rate (Config Q k)} {tag : Fin k → Y}

def Uses (w : Fin k → Fin m) (i : Fin m) (f : Config Q k → ℝ) :=
  ∀ x y, (∀ j, w j = i → x j = y j) → f x = f y

def spliceSlots (w : Fin k → Fin m) (i : Fin m) (x y : Config Q k) (j : Fin k) :=
  if w j = i then x j else y j

def flipSlots (Q : Type) (w : Fin k → Fin m) (i : Fin m) :
    Equiv.Perm (Config Q k × Config Q k) :=
  let f := fun z : Config Q k × Config Q k =>
    (spliceSlots w i z.2 z.1,spliceSlots w i z.1 z.2)
  let h : Function.Involutive f := by
      intro z
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        simp only [f,spliceSlots] <;> split <;> rfl
  ⟨f,f,h,h⟩

variable [Fintype Q] {u : Fin k → Dist Q}

theorem flip_lik (u : Fin k → Dist Q) (w : Fin k → Fin m) (i : Fin m)
    (x : Config Q k × Config Q k) :
    ((joint u).prod (joint u)) (flipSlots Q w i x) = ((joint u).prod (joint u)) x := by
  simp only [Dist.prod_apply,joint_apply,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  change u j (spliceSlots w i x.2 x.1 j) * u j (spliceSlots w i x.1 x.2 j) = _
  unfold spliceSlots
  split <;> simp [mul_comm]

theorem Uses.separate (hf : Uses w i f)
    (hg : ∀ x y, (∀ j, w j ≠ i → x j = y j) → g x = g y) (u : Fin k → Dist Q) :
    (joint u).E (fun x => f x * g x) = (joint u).E f * (joint u).E g := by
  let p := joint u
  let F (z : Config Q k × Config Q k) := f z.2 * g z.1
  have he (z) : F (flipSlots Q w i z) = f z.1 * g z.1 := by
    change f (spliceSlots w i z.1 z.2) * g (spliceSlots w i z.2 z.1) = _
    rw [hf (spliceSlots w i z.1 z.2) z.1 (fun _ h => ite_eq_left h),
      hg (spliceSlots w i z.2 z.1) z.1 (fun _ h => ite_eq_right h)]
  have hh := Equiv.sum_comp (flipSlots Q w i) (fun z => p.prod p z * F z)
  simp only [p,flip_lik,he] at hh
  change (p.prod p).E (fun z => f z.1 * g z.1) = (p.prod p).E F at hh
  rw [Dist.prod_E,Dist.prod_E] at hh
  simpa only [F,Dist.const,Dist.right,Dist.left] using! hh

theorem independent_slots (hw : ∀ i, Uses w i (W i)) (u : Fin k → Dist Q)
    (T : Finset (Fin m)) :
    (joint u).E (fun z => ∏ i ∈ T, W i z) = ∏ i ∈ T, (joint u).E (W i) := by
  induction T using Finset.induction_on with
  | empty => simp [Dist.const]
  | @insert i T hi ih =>
    have hg (x y : Config Q k) (h : ∀ j, w j ≠ i → x j = y j) :
        (∏ j ∈ T, W j x) = ∏ j ∈ T, W j y :=
      prod_congr rfl fun j hj => hw j _ _ fun a ha => h _ fun he =>
        hi ((ha.symm.trans he) ▸ hj)
    simp only [prod_insert hi,(hw i).separate (g := fun z => ∏ j ∈ T, W j z) hg,ih]

theorem Uses.ignore (hf : Uses w i f) (hj : i ≠ w j)
    (u : Fin k → Dist Q) (q : Q) :
    (joint (Function.update u j (atom q))).E f = (joint u).E f := by
  rw [← joint_set,Dist.image_E]
  exact (joint u).eq fun z => hf _ _ fun a ha =>
    Function.update_of_ne (fun he => hj ((ha.symm.trans (congrArg w he)))) _ _

/-- All likelihoods in row i ignore coordinates assigned to other rows. -/
def Localized (w : Fin k → Fin m) (D : Fin m → Rate (Config Q k)) :=
  ∀ i (F G : (Config Q k → ℝ) → ℝ), (∀ v, Uses w i v → F v = G v) → D i F = D i G

omit [Fintype Q] in
theorem localized_draw {R : Type} [Fintype R] (p : Fin m → Dist R)
    {V : Fin m → R → Config Q k → ℝ} (h : ∀ i y, Uses w i (V i y)) :
    Localized w (fun i => draw (p i) (V i)) :=
  fun i _ _ he => (p i).eq fun y => he _ (h i y)

end
end Sockets

