module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

/-- Finite probabilities for the sparse equation proof, adapted from the Selection library. -/
abbrev Dist (X : Type) [Fintype X] :=
  {p : X → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

variable {X Y : Type} [Fintype X] [Fintype Y]

instance : CoeFun (Dist X) (fun _ => X → ℝ) := ⟨Subtype.val⟩

namespace Dist
def E (p : Dist X) (f : X → ℝ) := ∑ i, p i * f i

theorem nn (p : Dist X) (i : X) : 0 ≤ p i := p.2.1 i
@[simp] theorem one (p : Dist X) : ∑ i, p i = 1 := p.2.2
theorem le (p : Dist X) (i : X) : p i ≤ 1 :=
  (single_le_sum (f := fun j => p j) (fun j _ => nn p j) (mem_univ i)).trans_eq (one p)

theorem ext {p q : Dist X} (h : ∀ i, p i = q i) : p = q :=
  Subtype.ext (funext h)

theorem eq (p : Dist X) {f g : X → ℝ} (h : ∀ i, f i = g i) : p.E f = p.E g :=
  congrArg _ (funext h)

theorem mono (p : Dist X) {f g : X → ℝ} (h : ∀ i, f i ≤ g i) : p.E f ≤ p.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (nn p i)

@[simp] theorem const (p : Dist X) (c : ℝ) : p.E (fun _ => c) = c := by
  unfold E
  rw [← Finset.sum_mul, one, one_mul]

theorem bounds (p : Dist X) {f : X → ℝ} {a b : ℝ} (h : ∀ i, f i ∈ Set.Icc a b) :
    p.E f ∈ Set.Icc a b :=
  ⟨(const p a).symm.trans_le (p.mono (fun i => (h i).1)),
   (p.mono fun i => (h i).2).trans_eq (const p b)⟩

theorem sub (p : Dist X) (f g : X → ℝ) :
    p.E (fun i => f i - g i) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem add (p : Dist X) (f g : X → ℝ) :
    p.E (fun i => f i + g i) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem right (p : Dist X) (f : X → ℝ) (c : ℝ) :
    p.E (fun i => f i * c) = p.E f * c := by
  simp only [E, Finset.sum_mul, mul_assoc]

theorem left (p : Dist X) (f : X → ℝ) (c : ℝ) :
    p.E (fun i => c * f i) = c * p.E f := by
  unfold E
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem div (p : Dist X) (f : X → ℝ) (c : ℝ) :
    p.E (fun i => f i / c) = p.E f / c := by
  simp only [div_eq_mul_inv,right]

theorem sum {I : Type*} (p : Dist X) (s : Finset I) (f : X → I → ℝ) :
    p.E (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, p.E (fun i => f i j) := by
  simp only [E,Finset.mul_sum]
  exact Finset.sum_comm

theorem swap (p : Dist X) (q : Dist Y) (f : X → Y → ℝ) :
    p.E (fun i => q.E (f i)) = q.E (fun j => p.E (fun i => f i j)) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem abs_le (p : Dist X) (f : X → ℝ) : |p.E f| ≤ p.E (fun i => |f i|) := by
  unfold E
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => by
    rw [abs_mul,abs_of_nonneg (p.nn i)])

theorem abs_bound (p : Dist X) {f : X → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |p.E f| ≤ c := (p.abs_le f).trans ((p.mono h).trans_eq (p.const c))

theorem nonneg (p : Dist X) {f : X → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ p.E f := (p.const 0).symm.trans_le (p.mono h)

def uniform (X : Type) [Fintype X] [Nonempty X] : Dist X :=
  ⟨fun _ => (Fintype.card X : ℝ)⁻¹, fun _ => by positivity, by
    simp⟩

theorem uniform_E [Nonempty X] (f : X → ℝ) :
    (uniform X).E f = (∑ i, f i) / Fintype.card X := by
  change (∑ i, (Fintype.card X : ℝ)⁻¹ * f i) = _
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Finite push-forward, including colliding images. -/
def image (p : Dist X) (v : X → Y) : Dist Y := by
  classical
  refine ⟨fun y => p.E fun i => if v i = y then 1 else 0,
    fun y => p.nonneg fun _ => by split <;> simp,?_⟩
  rw [← p.sum univ (fun i y => if v i = y then 1 else 0)]
  simp

theorem image_E (p : Dist X) (v : X → Y) (f : Y → ℝ) :
    (p.image v).E f = p.E (fun i => f (v i)) := by
  classical
  change (∑ y, (p.E fun i => if v i = y then 1 else 0) * f y) = _
  simp only [← Dist.right]
  rw [← p.sum univ (fun i y => (if v i = y then 1 else 0) * f y)]
  simp [ite_mul]

theorem ext_E {p q : Dist X} (h : ∀ f, p.E f = q.E f) : p = q := by
  classical
  apply Dist.ext
  intro i
  simpa [E,mul_ite] using h (fun j => if j = i then 1 else 0)

def prod (p : Dist X) (q : Dist Y) : Dist (X × Y) :=
  ⟨fun z => p z.1 * q z.2, fun _ => mul_nonneg (p.nn _) (q.nn _),by
    simp [Fintype.sum_prod_type,← Finset.mul_sum]⟩

theorem prod_apply (p : Dist X) (q : Dist Y) (z : X × Y) :
    p.prod q z = p z.1 * q z.2 := rfl

theorem prod_E (p : Dist X) (q : Dist Y) (f : X × Y → ℝ) :
    (p.prod q).E f = p.E fun x => q.E fun y => f (x,y) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [prod_apply,Finset.mul_sum,mul_assoc]

theorem uniform_comp [Nonempty X] [Nonempty Y] (e : X ≃ Y) (f : Y → ℝ) :
    (uniform X).E (f ∘ e) = (uniform Y).E f := by
  rw [uniform_E,uniform_E,Fintype.card_congr e]
  exact congrArg (· / (Fintype.card Y : ℝ)) (e.sum_comp f)

end Dist

end
end ModuleSAT
