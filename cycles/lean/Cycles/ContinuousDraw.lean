module
public import Cycles.Code

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Real Finset Labels
open scoped Classical

variable {X : Type} [Fintype X] [LinearOrder X]

theorem Dist.cdf_ext {p q : Dist X}
    (h : ∀ x, p.E (fun y => if y ≤ x then 1 else 0) = q.E (fun y => if y ≤ x then 1 else 0)) :
    p = q := by
  have he : p.image OrderDual.toDual = q.image OrderDual.toDual := by
    apply Dist.tail_ext
    funext x
    rw [Dist.tail,Dist.tail,Dist.image_E,Dist.image_E]
    exact h (OrderDual.ofDual x)
  exact Dist.ext_E fun f => by
    have hh := congrArg (fun r : Dist Xᵒᵈ => r.E (fun y => f (OrderDual.ofDual y))) he
    simp only [Dist.image_E] at hh
    exact hh

theorem uniform_test {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    ∫ u, (if u ≤ z then (1:ℝ) else 0) ∂unitLaw = z :=
  (integral_indicator_one (μ := unitLaw) (measurableSet_Iic (a := z))).trans (cdf h)

namespace Grid
variable (g : Grid)

def upper (t : ℝ) := univ.filter (fun x : g.X => min t 1 ≤ x.val)

theorem upper_ne (t : ℝ) : (g.upper t).Nonempty :=
  ⟨⟨1,g.one⟩, mem_filter.mpr ⟨mem_univ _,min_le_right ..⟩⟩

def tag (t : ℝ) := (g.upper t).min' (g.upper_ne t)

theorem tag_le (t : ℝ) (x : g.X) : g.tag t ≤ x ↔ min t 1 ≤ x.val := by
  have ht : min t 1 ≤ (g.tag t).val := (mem_filter.mp (min'_mem _ (g.upper_ne t))).2
  exact ⟨fun h => ht.trans h, fun h => min'_le (g.upper t) x (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem tag_code : Code g.tag := by
  intro a
  have he : {t | g.tag t = a} = {t | ∀ x : g.X, min t 1 ≤ x.val ↔ a ≤ x} := by
    ext t
    simp only [Set.mem_ofPred_eq,← tag_le]
    exact ⟨fun e x => by rw [e],fun hh => le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)⟩
  rw [he]
  exact ms_all fun _ => (measurableSet_le (measurable_id.min measurable_const)
    measurable_const).iff (ms_const _)

theorem tag_law : g.tag_code.law unitLaw = g.law := by
  apply Dist.cdf_ext
  intro x
  rw [g.tag_code.expect unitLaw]
  refine Eq.trans (integral_congr_ae ?_) ((uniform_test (g.bound _ x.property)).trans
    (g.cdf x.property).symm)
  filter_upwards [unit_ae] with t ht
  simp only [tag_le,min_eq_left ht.2]

theorem tag_iid {I : Type} [Fintype I] [DecidableEq I] (f : (I → g.X) → ℝ) :
    ∫ u, f (g.tag ∘ u) ∂cube I = (g.law.iid I).E f := by
  rw [cube,g.tag_code.iid unitLaw f,g.tag_law]

variable [OrderBot X]

theorem tag_draw {t : ℝ} (ht : t ≤ 1) {p : Dist X} (h : ∀ x, p.tail x ∈ g.pts) :
    p.draw (g.tag t).val = p.draw t := by
  apply eq_of_forall_le_iff
  intro x
  rw [Dist.draw_ge _ _ (g.bound _ (g.tag t).property).2,Dist.draw_ge _ _ ht]
  exact (g.tag_le t ⟨_,h x⟩).trans (by rw [min_eq_left ht])

end Grid

variable [OrderBot X]

theorem Dist.draw_event (p : Dist X) (t : ℝ) (a : X) :
    a ≤ p.draw t ↔ a = ⊥ ∨ t ≤ p.tail a := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h|h
  · simp [← h]
  rw [draw,Finset.le_sup_iff h,or_iff_right h.ne']
  exact ⟨fun ⟨_,hx,h'⟩ => ((mem_filter.mp hx).2).trans (p.tail_anti h'),
    fun h => ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,le_rfl⟩⟩

theorem Dist.draw_code (p : Dist X) : Code p.draw := by
  apply Code.order
  intro a
  simp only [draw_event]
  exact (ms_const _).union (measurableSet_le measurable_id measurable_const)

theorem Dist.uniform_draw (p : Dist X) : p.draw_code.law unitLaw = p := by
  apply tail_ext
  funext a
  rw [tail,p.draw_code.expect unitLaw]
  refine (integral_congr_ae ?_).trans (uniform_test (p.tail_bounds a))
  filter_upwards [unit_ae] with t ht
  simp only [p.draw_ge t ht.2]

theorem Dist.integral_draw (p : Dist X) (f : X → ℝ) :
    ∫ t, f (p.draw t) ∂unitLaw = p.E f := by rw [← p.draw_code.expect unitLaw f,p.uniform_draw]

end
end Cycles
