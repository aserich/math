module
public import Selection.Average

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

abbrev Eval (X : Type) := (X → ℝ) → ℝ
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Integration of continuous tests. A convenient interface for iterated
    expectations, including sums of several independent mark families. -/
structure Rules (E : Eval X) : Prop where
  add : ∀ {f g : X → ℝ}, Continuous f → Continuous g →
    E (fun x => f x + g x) = E f + E g
  left : ∀ (c : ℝ) {f : X → ℝ}, Continuous f → E (fun x => c * f x) = c * E f
  vary : ∀ {A : Type} [TopologicalSpace A] {f : A → X → ℝ},
    Continuous (Function.uncurry f) → Continuous fun a => E (f a)

def Swaps (E : Eval X) (F : Eval Y) : Prop :=
  ∀ {g : X → Y → ℝ}, Continuous (Function.uncurry g) →
    E (fun x => F (g x)) = F (fun y => E (fun x => g x y))

def CanSwap (E : Eval X) : Prop :=
  ∀ {Q : Type} [Fintype Q] (μ : Trial Q), Swaps E (av μ)

structure Regular (E : Eval X) : Prop extends Rules E where
  swap : ∀ {Y : Type} [TopologicalSpace Y] {F : Eval Y},
    Rules F → CanSwap F → Swaps E F

/-- Order bound on the indicated support. No measurability outside it
    is required for evaluating continuous tests. -/
def Supports (E : Eval X) (S : Set X) : Prop :=
  ∀ {f : X → ℝ}, Continuous f → (∀ x ∈ S, 0 ≤ f x) → 0 ≤ E f

variable {E : Eval X} {F : Eval Y}
def mass (E : Eval X) := E (fun _ => 1)

theorem Swaps.symm (h : Swaps E F) : Swaps F E := by
  intro f hf
  exact (h (g := fun x y => f y x) (hf.comp continuous_swap)).symm

theorem av_rules {Q : Type} [Fintype Q] (μ : Trial Q) : Rules (av μ) where
  add := av_add μ
  left := fun c {_} _ => av_left μ c _
  vary := fun {_} _ {_} h => av_vary continuous_const h

theorem av_can {Q : Type} [Fintype Q] (μ : Trial Q) : CanSwap (av μ) :=
  fun {_} _ ν {_} h => av_swap μ ν h

theorem av_reg {Q : Type} [Fintype Q] (μ : Trial Q) : Regular (av μ) :=
  ⟨av_rules μ, fun _ h => Swaps.symm (h μ)⟩

theorem av_support {Q : Type} [Fintype Q] (μ : Trial Q) :
    Supports (av μ) Set.univ :=
  fun {_} _ h => integral_nonneg (fun i => h i trivial)

theorem Regular.can (r : Regular E) : CanSwap E :=
  fun {_} _ μ => r.swap (av_rules μ) (av_can μ)

theorem Regular.flip (r : Regular E) (s : Regular F) {f : X → Y → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    E (fun x => F (f x)) = F (fun y => E (fun x => f x y)) :=
  r.swap s.toRules s.can hf

theorem Rules.const (r : Rules E) (c : ℝ) :
    E (fun _ => c) = c * mass E := by
  simpa only [mul_one, mass] using r.left c (continuous_const (y := (1:ℝ)))

theorem Rules.zero (r : Rules E) : E (fun _ => 0) = 0 := by
  rw [r.const,zero_mul]

theorem Rules.right (r : Rules E) (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    E (fun x => f x * c) = E f * c := by
  rw [mul_comm (E f), ← r.left c hf]
  exact congrArg E (funext fun x => mul_comm _ _)

theorem Rules.sub (r : Rules E) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : E (fun x => f x - g x) = E f - E g := by
  simpa only [Pi.mul_apply,neg_one_mul,sub_eq_add_neg] using
    (r.add hf (continuous_const.mul hg)).trans
      (congrArg (E f + ·) (r.left (-1) hg))

theorem Rules.div (r : Rules E) (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    E (fun x => f x / c) = E f / c := by
  simp only [div_eq_mul_inv,r.right _ hf]

theorem Rules.sum (r : Rules E) {I : Type*} (s : Finset I) {f : I → X → ℝ}
    (h : ∀ i ∈ s, Continuous (f i)) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r.zero
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Continuous (f i) := fun i hi => h i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    rw [r.add (h a (mem_insert_self _ _)) (continuous_finsetSum s hs),ih hs]

theorem Supports.le {S : Set X} (p : Supports E S) (r : Rules E)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ S, f x ≤ g x) : E f ≤ E g := by
  have hn := p (hg.sub hf) (fun x hx => sub_nonneg.mpr (h x hx))
  change 0 ≤ E (fun x => g x - f x) at hn
  rwa [r.sub hg hf,sub_nonneg] at hn

theorem Supports.eq {S : Set X} (p : Supports E S) (r : Rules E)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ S, f x = g x) : E f = E g :=
  le_antisymm (p.le r hf hg fun x hx => (h x hx).le) (p.le r hg hf fun x hx => (h x hx).ge)

theorem Supports.bound {S : Set X} (p : Supports E S) (r : Rules E)
    {f : X → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ x ∈ S, |f x| ≤ c) :
    |E f| ≤ c * mass E := by
  apply abs_le.mpr
  constructor
  · rw [← neg_mul,← r.const]
    exact p.le r continuous_const hf fun x hx => (abs_le.mp (h x hx)).1
  · rw [← r.const]
    exact p.le r hf continuous_const fun x hx => (abs_le.mp (h x hx)).2

theorem Supports.mass_nn {S : Set X} (p : Supports E S) : 0 ≤ mass E :=
  p continuous_const fun _ _ => zero_le_one

theorem Supports.mono {S T : Set X} (p : Supports E S) (h : S ⊆ T) :
    Supports E T := fun {_} hf hn => p hf fun x hx => hn x (h hx)

end
end Selection

