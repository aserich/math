module

public import OddSpin.Direct

@[expose] public section

open Filter Topology
namespace OddSpin.Kernel

noncomputable section

/-!
Concatenation of independent lists as a commutative product of
hierarchies. Instead of assuming concatenation on their log values,
derive it from independent products at each separate level.
-/

theorem Law.bind_comm {X : Type} (f : X → X → X) (h : ∀ x y, f x y = f y x) (μ ν : Law X) :
    μ.bind₂ ν f = ν.bind₂ μ f := by
  apply Law.eq (by simp) (by simp)
  intro g
  rw [Law.bind₂_avg,Law.bind₂_avg, Law.swap μ ν (fun x y => g (f x y))]
  apply Law.congr
  intro i
  apply Law.congr
  intro j
  rw [h]

theorem Law.bind_assoc {X : Type} (f : X → X → X)
    (h : ∀ x y z, f (f x y) z = f x (f y z)) (μ ν ρ : Law X) :
    (μ.bind₂ ν f).bind₂ ρ f = μ.bind₂ (ν.bind₂ ρ f) f := by
  apply Law.eq (by simp) (by simp)
  intro g
  simp only [Law.bind₂_avg,h]

theorem Law.map_bind {X : Type} (f : X → X → X) (g : X → X)
    (h : ∀ x y, g (f x y) = f (g x) (g y)) (μ ν : Law X) :
    (μ.bind₂ ν f).map g = (μ.map g).bind₂ (ν.map g) f := by
  apply Law.eq (by simp) (by simp)
  intro w
  simp only [Law.bind₂_avg,Law.map_avg,h]

def fuse : (ms : List ℝ) → Hier ms → Hier ms → Hier ms
  | [], x, y => (⟨x.up*y.up, x.dn*y.dn, mul_pos x.pos_up y.pos_up,
                    mul_pos x.pos_dn y.pos_dn⟩ : Weight)
  | _::ms, μ, ν => Law.bind₂ (X := Hier ms) (Y := Hier ms) μ ν (fuse ms)

def flip : (ms : List ℝ) → Hier ms → Hier ms
  | [], x => (⟨x.dn, x.up, x.pos_dn, x.pos_up⟩ : Weight)
  | _::ms, μ => Law.map (X := Hier ms) (flip ms) μ

def unit : (ms : List ℝ) → Hier ms
  | [] => (⟨1,1,one_pos,one_pos⟩ : Weight)
  | _::ms => Law.point (unit ms)

@[simp] theorem fuse_node (m : ℝ) (ms : List ℝ) (x y : Law (Hier ms)) :
    fuse (m::ms) x y = x.bind₂ y (fuse ms) := rfl
@[simp] theorem flip_node (m : ℝ) (ms : List ℝ) (x : Law (Hier ms)) :
    flip (m::ms) x = x.map (flip ms) := rfl
@[simp] theorem unit_node (m : ℝ) (ms : List ℝ) :
    unit (m::ms) = Law.point (unit ms) := rfl

theorem fuse_comm (ms : List ℝ) (x y : Hier ms) : fuse ms x y = fuse ms y x := by
  induction ms with
  | nil => simp only [fuse, mul_comm]
  | cons _ ms ih => exact Law.bind_comm _ ih x y

theorem fuse_assoc (ms : List ℝ) (x y z : Hier ms) :
    fuse ms (fuse ms x y) z = fuse ms x (fuse ms y z) := by
  induction ms with
  | nil => simp only [fuse, mul_assoc]
  | cons _ ms ih => exact Law.bind_assoc _ ih x y z

theorem flip_fuse (ms : List ℝ) (x y : Hier ms) :
    flip ms (fuse ms x y) = fuse ms (flip ms x) (flip ms y) := by
  induction ms with
  | nil => rfl
  | cons _ ms ih => exact Law.map_bind _ _ ih x y

theorem flip_unit (ms : List ℝ) : flip ms (unit ms) = unit ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [unit_node, flip_node]
    apply Law.eq (by simp) (by simp)
    intro w
    simp [ih]

theorem fuse_unit_unit (ms : List ℝ) : fuse ms (unit ms) (unit ms) = unit ms := by
  induction ms with
  | nil => simp [unit,fuse]
  | cons m ms ih =>
    rw [unit_node, fuse_node]
    apply Law.eq (by simp) (by simp)
    intro w
    simp [ih]

theorem fuse_flip (ms : List ℝ) (x y : Hier ms) : fuse ms x (flip ms y) = join ms x y := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [flip_node, fuse_node, join]
    apply Law.eq (by simp) (by simp)
    intro w
    simp only [Law.bind₂_avg,Law.map_avg,ih]

theorem unit_val (ms : List ℝ) : val ms (unit ms) = 0 := by
  induction ms with
  | nil => norm_num [val,mass,unit]
  | cons m ms ih => simp [val,unit,level,ih]

end
end OddSpin.Kernel
