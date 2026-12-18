module
public import Cycles.Scan

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

/-- A finite partition for exact integration of step functions on the unit interval. -/
structure Grid where
  pts : Finset ℝ
  zero : (0 : ℝ) ∈ pts
  one : (1 : ℝ) ∈ pts
  bound : ∀ x ∈ pts, x ∈ Set.Icc (0 : ℝ) 1

namespace Grid

def Of (s : Finset ℝ) : Grid where
  pts := insert 1 (insert 0 (s.filter (· ∈ Set.Icc (0 : ℝ) 1)))
  zero := mem_insert_of_mem (mem_insert_self ..)
  one := mem_insert_self ..
  bound x hx := by
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨zero_le_one,le_rfl⟩
    · rcases mem_insert.mp h with rfl|h
      · exact ⟨le_rfl,zero_le_one⟩
      · exact (mem_filter.mp h).2

theorem mem_Of {s : Finset ℝ} {u : ℝ} (hu : u ∈ s) (h : u ∈ Set.Icc (0 : ℝ) 1) :
    u ∈ (Of s).pts := mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hu,h⟩))

variable (g : Grid)
abbrev X := ↥g.pts
instance : Bot g.X := ⟨⟨0,g.zero⟩⟩
instance : OrderBot g.X := ⟨fun x => (g.bound _ x.property).1⟩
instance : Nonempty g.X := ⟨⊥⟩

def top (s : Finset g.X) : ℝ :=
  (insert 0 (s.image Subtype.val)).max' (insert_nonempty ..)

theorem top_le (s : Finset g.X) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ s, x.val ≤ c) :
    g.top s ≤ c := by
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact h x hx

theorem le_top (s : Finset g.X) (x : g.X) (hx : x ∈ s) : x.val ≤ g.top s :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hx))

@[simp] theorem empty : g.top ∅ = 0 := by simp [top]

@[simp] theorem full : g.top univ = 1 := by
  exact le_antisymm (g.top_le _ zero_le_one fun x _ => (g.bound _ x.property).2)
    (g.le_top _ ⟨_,g.one⟩ (mem_univ _))

def law : Dist g.X := by
  let r : g.X → ℝ := Subtype.val
  refine ⟨fun x => g.top (insert x (before r univ x)) - g.top (before r univ x), ?_, ?_⟩
  · intro x
    refine sub_nonneg.mpr (le_trans (g.top_le _ (g.bound _ x.property).1 ?_)
      (g.le_top _ x (mem_insert_self ..)))
    intro y hy
    exact (mem_before.mp hy).2.le
  · have h := telescope r (fun _ _ => Subtype.ext) univ g.top
    rw [full,empty,sub_zero] at h
    exact h

theorem cdf {z : ℝ} (hz : z ∈ g.pts) :
    g.law.E (fun x => if x.val ≤ z then 1 else 0) = z := by
  let s := univ.filter (fun x : g.X => x.val ≤ z)
  have init : ∀ x ∈ s, ∀ y : g.X, y.val < x.val → y ∈ s :=
    fun _ hx _ hy => mem_filter.mpr ⟨mem_univ _,hy.le.trans (mem_filter.mp hx).2⟩
  have ht : g.top s = z := le_antisymm
    (g.top_le s (g.bound _ hz).1 (fun x hx => (mem_filter.mp hx).2))
    (g.le_top _ ⟨z,hz⟩ (mem_filter.mpr ⟨mem_univ _,le_rfl⟩))
  unfold Dist.E
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  exact (telescope_cut Subtype.val (fun _ _ => Subtype.ext) s init g.top).trans
    (by rw [ht,empty,sub_zero])

end Grid

namespace Dist

variable {X : Type} [Fintype X] [LinearOrder X]
def tail (p : Dist X) (x : X) := p.E (fun y => if x ≤ y then 1 else 0)

theorem tail_bounds (p : Dist X) (x : X) : p.tail x ∈ Set.Icc (0:ℝ) 1 :=
  p.bounds (fun i => by split <;> simp)

theorem tail_anti (p : Dist X) : Antitone p.tail := by
  intro x y h
  apply p.mono
  intro i
  split <;> split <;> first | solve | norm_num | exact False.elim (by order)

theorem tail_ext {p q : Dist X} (h : p.tail = q.tail) : p = q := by
  apply Dist.ext
  by_contra! hd
  let s := univ.filter (fun i => p i ≠ q i)
  obtain ⟨i,hi,hmax⟩ := exists_max_image s id (by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  apply (mem_filter.mp hi).2
  have ht := congrFun h i
  unfold tail E at ht
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun y => q y * _) (mem_univ i)] at ht
  have hrest : ∑ j ∈ univ.erase i, p j * (if i ≤ j then 1 else 0) =
      ∑ j ∈ univ.erase i, q j * (if i ≤ j then 1 else 0) := by
    apply sum_congr rfl
    intro j hj
    split
    next hij =>
      have he : p j = q j := by
        by_contra hne
        exact (mem_erase.mp hj).1 (le_antisymm (hmax j (mem_filter.mpr ⟨mem_univ _,hne⟩)) hij)
      rw [he]
    next => simp
  rw [hrest,add_left_inj] at ht
  simpa using ht

variable [OrderBot X]

def draw (p : Dist X) (t : ℝ) : X :=
  (univ.filter (fun x => t ≤ p.tail x)).sup id

@[simp] theorem tail_bot (p : Dist X) : p.tail ⊥ = 1 := by simp [tail]

theorem draw_ge (p : Dist X) (t : ℝ) (ht : t ≤ 1) (x : X) :
    x ≤ p.draw t ↔ t ≤ p.tail x := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · rw [← h, tail_bot]
    exact iff_of_true bot_le ht
  rw [draw, Finset.le_sup_iff h]
  exact ⟨fun ⟨y,hy,hxy⟩ => ((mem_filter.mp hy).2).trans (p.tail_anti hxy),
    fun h => ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,le_rfl⟩⟩

theorem draw_law (p : Dist X) (g : Grid) (h : ∀ x, p.tail x ∈ g.pts) :
    g.law.image (fun u => p.draw u.val) = p := by
  apply tail_ext
  funext x
  unfold tail
  rw [image_E]
  exact (g.law.eq (fun u => by simp only [p.draw_ge _ (g.bound _ u.property).2 x,tail])).trans (g.cdf (h x))

end Dist
end
end Cycles
