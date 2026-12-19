module

public import Capacity.Product

/-! Independent coordinates reused across the code. Each individual
computation sees disjoint subsets of the random table. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

def Uses {G Ω A : Type} (s : Set G) (f : (G → Ω) → A) : Prop :=
  ∀ x y, (∀ g ∈ s, x g = y g) → f x = f y

namespace Uses
variable {G Ω A B : Type} {s t : Set G} {f : (G → Ω) → A}
theorem more (h : Uses s f) (hst : s ⊆ t) : Uses t f :=
  fun x y he ↦ h x y (fun g hg ↦ he g (hst hg))
theorem comp (h : Uses s f) (u : A → B) : Uses s (fun x ↦ u (f x)) :=
  fun x y he ↦ congrArg u (h x y he)
end Uses

namespace FD

variable {G Ω A B I U : Type} [Fintype G] [DecidableEq G] [Fintype Ω]
  [Fintype A] [Fintype B] [Fintype I]

/-- Product test functions determine even non-finite-valued statistics
on finite sample spaces. -/
theorem tests (p : FD A) (q : FD B) (a : A → I → U) (b : B → I → U)
    (h : ∀ f : I → U → ℝ, p.E (fun x ↦ ∏ i, f i (a x i)) = q.E (fun y ↦ ∏ i, f i (b y i)))
    (f : (I → U) → ℝ) : p.E (fun x ↦ f (a x)) = q.E (fun y ↦ f (b y)) := by
  classical
  let s := univ.image a ∪ univ.image b
  have he (v w : I → U) : (∏ i, if v i = w i then (1:ℝ) else 0) = if v = w then 1 else 0 := by
    by_cases hw : v = w
    · simp [hw]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext hw)
    rw [ite_eq_right hw]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hc (w : I → U) :
      p.E (fun x ↦ if a x = w then (1:ℝ) else 0) =
      q.E (fun x ↦ if b x = w then (1:ℝ) else 0) := by
    simpa only [he] using h (fun i z ↦ if z = w i then 1 else 0)
  have rep (v : I → U) (hv : v ∈ s) :
      f v = ∑ w ∈ s, (if v = w then (1:ℝ) else 0)*f w := by simp [hv,ite_mul]
  have ha := p.agree (fun x ↦ rep (a x) (mem_union_left _ (mem_image_of_mem a (mem_univ _))))
  have hb := q.agree (fun x ↦ rep (b x) (mem_union_right _ (mem_image_of_mem b (mem_univ _))))
  rw [ha,hb,FD.sum,FD.sum]
  exact sum_congr rfl fun w _ ↦ by rw [mul_right,mul_right,hc]

variable (p : FD Ω)
abbrev bank (G : Type) [Fintype G] [DecidableEq G] (p : FD Ω) := pi (fun _ : G ↦ p)

theorem resample (s : Set G) [DecidablePred (· ∈ s)] (f : (G → Ω) → ℝ) :
    (bank G p).E f = (bank G p).E fun x ↦ (bank G p).E fun y ↦
      f fun g ↦ if g ∈ s then x g else y g := by
  apply tests (bank G p) ((bank G p).tensor (bank G p)) id
    (fun z g ↦ if g ∈ s then z.1 g else z.2 g) _ f |>.trans
  · rw [tensor_E]
  intro u
  let a (g : G) (v : Ω) := if g ∈ s then u g v else 1
  let b (g : G) (v : Ω) := if g ∈ s then 1 else u g v
  have h (x y : G → Ω) :
      (∏ g, u g (if g ∈ s then x g else y g)) =
      (∏ g, a g (x g))*(∏ g, b g (y g)) := by
    rw [← prod_mul_distrib]
    apply Fintype.prod_congr
    intro g
    by_cases hg : g ∈ s <;> simp [a,b,hg]
  simp only [tensor_E,h,mul_left,mul_right,id_eq,bank,pi_E_prod]
  rw [← prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun g ↦ by
    by_cases hg : g ∈ s <;> simp [a,b,hg]

theorem draw (g : G) (f : Ω → (G → Ω) → ℝ)
    (h : ∀ v,Uses {k | g ≠ k} (f v)) :
    (bank G p).E (fun x ↦ f (x g) x) = p.E fun v ↦ (bank G p).E (f v) := by
  classical
  rw [resample p {g}]
  refine Eq.trans ?_ (pi_E_coord (fun _ : G ↦ p) g (fun v ↦ (bank G p).E (f v)))
  apply agree
  intro x
  apply agree
  intro y
  simp only [Set.mem_singleton_iff,ite_true]
  apply h
  exact fun k hk ↦ ite_eq_right (Ne.symm hk)

theorem separate (s t : Set G) (hd : Disjoint s t)
    {f u : (G → Ω) → ℝ} (hf : Uses s f) (hu : Uses t u) :
    (bank G p).E (fun x ↦ f x*u x) = (bank G p).E f * (bank G p).E u := by
  classical
  rw [resample p s,← mul_right]
  apply agree
  intro x
  rw [← mul_left]
  apply agree
  intro y
  exact congrArg₂ (· * ·) (hf _ x (fun _ hg ↦ ite_eq_left hg))
    (hu _ y (fun _ hg ↦ ite_eq_right fun h ↦ Set.disjoint_left.mp hd h hg))

omit [Fintype I] in
theorem factors (s : I → Set G) (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (f : I → (G → Ω) → ℝ) (hf : ∀ i,Uses (s i) (f i)) (t : Finset I) :
    (bank G p).E (fun x ↦ ∏ i ∈ t, f i x) = ∏ i ∈ t,(bank G p).E (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [prod_insert hi]
    rw [← ih]
    apply separate p (s i) {g | ∃ j ∈ t,g ∈ s j} _ (hf i)
    · intro x y he
      exact prod_congr rfl fun j hj ↦ hf j x y (fun g hg ↦ he g ⟨j,hj,hg⟩)
    rw [Set.disjoint_left]
    rintro g hg ⟨j,hj,he⟩
    exact Set.disjoint_left.mp (hd (by rintro rfl;contradiction : i ≠ j)) hg he

variable [DecidableEq I] {Y : I → Type} [∀ i,Fintype (Y i)]

theorem joint (s : I → Set G) (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (a : I → (G → Ω) → U) (ha : ∀ i,Uses (s i) (a i))
    (q : ∀ i, FD (Y i)) (b : ∀ i,Y i → U)
    (h : ∀ i, ∀ f : U → ℝ,(bank G p).E (fun x ↦ f (a i x)) = (q i).E (fun y ↦ f (b i y)))
    (f : (I → U) → ℝ) :
    (bank G p).E (fun x ↦ f fun i ↦ a i x) = (pi q).E (fun y ↦ f fun i ↦ b i (y i)) := by
  apply tests (bank G p) (pi q) (fun x i ↦ a i x) (fun y i ↦ b i (y i)) _ f
  intro u
  rw [factors p s hd (fun i x ↦ u i (a i x)) (fun i ↦ (ha i).comp (u i)),
    pi_E_prod q (fun i y ↦ u i (b i y))]
  exact Fintype.prod_congr _ _ fun i ↦ h i _

end FD
end
end Capacity

