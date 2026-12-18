module
public import Cycles.Levels

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

namespace Sorted

theorem closer {x y z w : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hzy : z ≤ y)
    (he : x + y = z + w) :
    negMulLog x + negMulLog y ≤ negMulLog z + negMulLog w := by
  rcases (hxz.trans hzy).eq_or_lt with h|h
  · have hz := le_antisymm hxz (hzy.trans h.ge)
    have hw : y = w := by linarith
    rw [hz,hw]
  have hy : 0 ≤ y := hx.trans h.le
  let a := (y-z) / (y-x)
  let b := (z-x) / (y-x)
  have hd := sub_pos.mpr h
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hzy) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxz) hd.le
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, sub_add_sub_cancel,div_self hd.ne']
  have hz : a * x + b * y = z := by
    unfold a b
    field_simp
    ring
  have hw : b * x + a * y = w := by
    rw [show w = x+y-z by linarith]
    nlinarith only [hz,congrArg (· * x) hab,congrArg (· * y) hab]
  have h1 := concaveOn_negMulLog.2 (show x ∈ Set.Ici 0 from hx) hy ha hb hab
  have h2 := concaveOn_negMulLog.2 (show x ∈ Set.Ici 0 from hx) hy hb ha
    (show b + a = 1 by rw [add_comm,hab])
  simp only [smul_eq_mul,hz,hw] at h1 h2
  nlinarith only [h1,h2,congrArg (· * negMulLog x) hab,congrArg (· * negMulLog y) hab]

theorem uncross {x y a b : ℝ} (hx : a ≤ x) (hy : b ≤ y) :
    negMulLog (x-a) + negMulLog (y-b) ≤
    negMulLog (max x y - max a b) + negMulLog (min x y - min a b) := by
  rcases le_total x y with h|h <;> rcases le_total a b with k|k
  · rw [max_eq_right h,max_eq_right k,min_eq_left h,min_eq_left k,add_comm]
  · rw [max_eq_right h,max_eq_left k,min_eq_left h,min_eq_right k]
    exact closer (by linarith) (by linarith) (by linarith) (by ring)
  · rw [max_eq_left h,max_eq_right k,min_eq_right h,min_eq_left k,add_comm]
    exact closer (by linarith) (by linarith) (by linarith) (by ring)
  · rw [max_eq_left h,max_eq_left k,min_eq_right h,min_eq_right k]

variable {X : Type} [Fintype X] [LinearOrder X]

def above (a : X) := univ.filter (a < ·)

def nextVal (v : X → ℝ) (a : X) : ℝ :=
  if h : (above a).Nonempty then v ((above a).min' h) else 0

theorem next_tail (p : Dist X) (a : X) :
    nextVal p.tail a = p.E (fun x => if a < x then 1 else 0) := by
  unfold nextVal
  split
  next h =>
    apply p.eq
    intro x
    have ha : (above a).min' h ≤ x ↔ a < x :=
      ⟨fun he => lt_of_lt_of_le (mem_filter.mp (min'_mem _ h)).2 he,
        fun he => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
    simp only [ha]
  next h =>
    have hn (x : X) : ¬a < x := fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    simp [hn]

theorem tail_diff (p : Dist X) (a : X) : p.tail a - nextVal p.tail a = p a := by
  rw [next_tail,Dist.tail,← Dist.sub]
  have he (x : X) : (if a ≤ x then (1:ℝ) else 0) - (if a < x then 1 else 0) =
      if x = a then 1 else 0 := by
    rcases lt_trichotomy a x with h|h|h
    · simp [h,h.le,h.ne']
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne]
  simp only [he]
  simp [Dist.E,mul_ite]

def ent (v : X → ℝ) := ∑ a, negMulLog (v a - nextVal v a)

theorem ent_tail (p : Dist X) : ent p.tail = p.H := by simp [ent,tail_diff,Dist.H]

variable (g : Grid)
def gridEnt (v : X → g.X) := ent (fun a => (v a).val)

theorem super : AttractiveOn (gridEnt (X := X) g) Antitone := by
  intro u v hu hv
  unfold gridEnt ent
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases h : (above a).Nonempty
  · have ha : a ≤ (above a).min' h := (mem_filter.mp (min'_mem _ h)).2.le
    simp only [nextVal,dite_eq_left h,Pi.sup_apply,Pi.inf_apply]
    exact uncross (show (u _).val ≤ (u a).val from hu ha)
      (show (v _).val ≤ (v a).val from hv ha)
  · simp only [nextVal,dite_eq_right h,Pi.sup_apply,Pi.inf_apply]
    have e := uncross (g.bound _ (u a).property).1 (g.bound _ (v a).property).1
    rw [max_self,min_self] at e
    exact e
variable [OrderBot X]

def read (v : X → g.X) (u : g.X) :=
  (univ.filter fun a => u ≤ v a).sup id

theorem read_ge {v : X → g.X} (hv : Antitone v) (h0 : (v ⊥).val = 1) (u : g.X) (a : X) :
    a ≤ read g v u ↔ u ≤ v a := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h|h
  · rw [← h]
    have hu : u.val ≤ (v ⊥).val := h0 ▸ (g.bound _ u.property).2
    exact iff_of_true bot_le hu
  rw [read, Finset.le_sup_iff h]
  exact ⟨fun ⟨_,hb,hb'⟩ => ((mem_filter.mp hb).2).trans (hv hb'),
    fun h => ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,le_rfl⟩⟩

def ofTails (v : X → g.X) := g.law.image (read g v)

theorem ofTails_eq {v : X → g.X} (hv : Antitone v) (h0 : (v ⊥).val = 1) (a : X) :
    (ofTails g v).tail a = (v a).val := by
  rw [Dist.tail,ofTails,Dist.image_E]
  simp only [read_ge g hv h0]
  exact g.cdf (v a).property

theorem ofTails_ent {v : X → g.X} (hv : Antitone v) (h0 : (v ⊥).val = 1) :
    gridEnt g v = (ofTails g v).H := by
  rw [← ent_tail]
  exact congrArg ent (funext (ofTails_eq g hv h0)).symm

/-- A law of tail vectors on a common grid, represented by its one-dimensional
marginals. -/
structure Bundle (X : Type) [Fintype X] [LinearOrder X] [OrderBot X] (g : Grid) where
  d : X → Dist g.X
  mono : MonotoneTails d
  first : ∀ u, (d ⊥).tail u = 1

variable {g}

namespace Bundle
variable (b : Bundle X g)
def sorted (z : ℝ) : Dist X := ofTails g (fun i => (b.d i).draw z)

theorem first_draw {z : ℝ} (hz : z ≤ 1) : ((b.d ⊥).draw z).val = 1 := by
  have hm : (⟨1,g.one⟩ : g.X) ≤ (b.d ⊥).draw z :=
    ((b.d ⊥).draw_ge _ hz _).mpr (by rw [b.first]; exact hz)
  exact le_antisymm (g.bound _ ((b.d ⊥).draw z).property).2 hm

theorem sorted_tail {z : ℝ} (hz : z ≤ 1) (a : X) :
    (b.sorted z).tail a = ((b.d a).draw z).val :=
  ofTails_eq g (anti_draw _ b.mono hz) (b.first_draw hz) a

theorem open_iff {z : ℝ} (hz : z ≤ 1) (u : g.X) (a : X) :
    a ≤ (b.sorted z).draw u.val ↔ z ≤ (b.d a).tail u := by
  rw [Dist.draw_ge _ _ (g.bound _ u.property).2,b.sorted_tail hz]
  exact (b.d a).draw_ge z hz u

theorem entropy {Y : Type} [Fintype Y] (law : Dist Y) (p : Y → Dist X)
    (hp : ∀ y a, (p y).tail a ∈ g.pts)
    (hd : ∀ a, law.image (fun y => (⟨(p y).tail a,hp y a⟩ : g.X)) = b.d a)
    (z : Grid) (hz : ∀ a u, (b.d a).tail u ∈ z.pts) :
    law.E (fun y => (p y).H) ≤ z.law.E (fun t => (b.sorted t.val).H) := by
  let v : Y → X → g.X := fun y a => ⟨(p y).tail a,hp y a⟩
  have hv (y : Y) : Antitone (v y) := fun _ _ h => (p y).tail_anti h
  have he := sorted_payoff b.d law v hv hd b.mono (gridEnt g) (super g) z hz
  exact (law.eq (fun y => (ent_tail (p y)).symm)).trans_le <| he.trans_eq <|
    z.law.eq fun t => ofTails_ent g (anti_draw _ b.mono (z.bound _ t.property).2)
      (b.first_draw (z.bound _ t.property).2)

end Bundle
end Sorted
end
end Cycles
