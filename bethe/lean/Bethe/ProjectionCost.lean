module
public import Bethe.Kernel
public import Bethe.Policy

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]


def Supported (p r : Dist X) := ∀ i, 0 < p i → 0 < r i

theorem image_pos (p : Dist X) (g : X → Y) {i : X} (hi : 0 < p i) :
    0 < p.image g (g i) := by
  let f (j : X) := p j * (if g j = g i then (1:ℝ) else 0)
  have he : f i = p i := by simp [f]
  rw [← he] at hi
  exact hi.trans_le (Finset.single_le_sum (f:=f)
    (fun j _ => mul_nonneg (p.nn _) (by split <;> norm_num)) (mem_univ i))

theorem Supported.map {p r : Dist X} (h : Supported p r) (g : X → Y) :
    Supported (p.image g) (r.image g) := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := p.image_support hy
  exact image_pos r g (h i hi)

def cross (r : Dist X) (g : X → Y) (i : X) :=
  -log (r i) - -log (r.image g (g i))

theorem cross_self (r : Dist X) (g : X → Y) :
    r.E (cross r g) = r.H - (r.image g).H := by
  rw [Dist.H_eq,Dist.H_eq,Dist.image_E,← Dist.sub];rfl

theorem conditional_cross (p r : Dist X) (g : X → Y) (h : Supported p r) :
    p.H - (p.image g).H ≤ p.E (cross r g) := by
  let w (a : Y) := p.image g a / r.image g a
  have hw (i : X) (hi : 0 < p i) : 0 < w (g i) :=
    div_pos (image_pos p g hi) (image_pos r g (h _ hi))
  have hs : r.E (fun i => w (g i)) = 1 := by
    rw [← r.image_E g,Dist.E]
    refine Eq.trans ?_ (p.image g).one
    apply sum_congr rfl
    intro y _
    rcases (p.image g).nn y |>.eq_or_lt with he|he
    · simp [w,← he]
    exact mul_div_cancel₀ _ (h.map g y he).ne'
  let d : Dist X := ⟨fun i => r i * w (g i), fun i =>
    mul_nonneg (r.nn i) (div_nonneg ((p.image g).nn _) ((r.image g).nn _)),hs⟩
  have hh : Supported p d := fun i hi => mul_pos (h i hi) (hw i hi)
  rw [sub_le_iff_le_add,Dist.H_eq (p.image g),Dist.image_E,← Dist.add]
  refine (Dist.support_cross p d hh).trans_eq (p.support_eq ?_)
  intro i hi
  change -log (r i * w (g i)) = _
  rw [log_mul (h i hi).ne' (hw i hi).ne',cross]
  unfold w
  rw [log_div (image_pos p g hi).ne' (image_pos r g (h i hi)).ne']
  ring

end
end Bethe.Reveal
