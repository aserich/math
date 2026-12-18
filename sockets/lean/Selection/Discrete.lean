module
public import Selection.Support

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Dist

theorem E_mean [TopologicalSpace X] (p : Dist X) : Mean p.E := by
  have he : p.E = ∑ i, p i • point i := by
    funext g
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point,E]
  refine ⟨?_,?_,p.const _⟩
  · rw [he]
    exact reg_sum univ fun i _ => (point_reg i).scale _
  exact fun {_} _ h => p.nonneg fun i => h i trivial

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

theorem image_ct (v : X → Y) : Continuous fun p : Dist X => p.image v := by
  classical
  apply Continuous.subtype_mk
  exact continuous_pi fun _ => continuous_E continuous_id fun _ => continuous_const

theorem image_comp (p : Dist X) (v : X → Y) (w : Y → I) :
    (p.image v).image w = p.image (w ∘ v) := by
  classical
  apply Dist.ext
  intro i
  exact image_E _ _ (fun j => if w j = i then 1 else 0)

theorem ext_E {p q : Dist X} (h : ∀ f, p.E f = q.E f) : p = q := by
  classical
  apply Dist.ext
  intro i
  simpa [E,mul_ite] using h (fun j => if j = i then 1 else 0)

theorem image_id (p : Dist X) : p.image id = p := ext_E (image_E p id)

theorem image_replace (p : Dist X) {v w : X → Y} (h : ∀ i, v i = w i) :
    p.image v = p.image w := congrArg _ (funext h)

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

theorem prod_ct {Z : Type} [TopologicalSpace Z] {p : Z → Dist X} {q : Z → Dist Y}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun z => (p z).prod (q z) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    ((continuous_apply i.1).comp hp).mul ((continuous_apply i.2).comp hq)

theorem uniform_comp [Nonempty X] [Nonempty Y] (e : X ≃ Y) (f : Y → ℝ) :
    (uniform X).E (f ∘ e) = (uniform Y).E f := by
  rw [uniform_E,uniform_E,Fintype.card_congr e]
  exact congrArg (· / (Fintype.card Y : ℝ)) (e.sum_comp f)

end Dist

theorem batch_finite (p : Dist X) (d : ℕ) (g : (Fin d → X) → ℝ) :
    batch p.E d g = (independent p).E g := by
  induction d with
  | zero =>
    rw [batch]
    have he (v : Fin 0 → X) : g v = g Fin.elim0 := congrArg g (Subsingleton.elim _ _)
    exact (congrArg (independent p).E (funext he)).trans ((independent p).const _) |>.symm
  | succ d ih =>
    rw [batch]
    change _ = ∑ z : Fin (d+1) → X, (∏ i, p (z i)) * g z
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => X)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ih]
    unfold Dist.E
    simp only [Finset.mul_sum,mul_assoc]
    rfl

theorem batch_uniform [Nonempty X] (d : ℕ) (g : (Fin d → X) → ℝ) :
    batch (Dist.uniform X).E d g = (Dist.uniform (Fin d → X)).E g := by
  rw [batch_finite]
  have he : independent (V := Fin d) (Dist.uniform X) = Dist.uniform (Fin d → X) := by
    apply Dist.ext
    intro x
    change (∏ _i : Fin d, (Fintype.card X : ℝ)⁻¹) = (Fintype.card (Fin d → X) : ℝ)⁻¹
    simp
  rw [he]

end
end Selection

