module

public import OddSpin.Message

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
Independent random variables with a quenched level followed by
a common hierarchy. The identities below retain shared prefixes.
-/

variable {X Y Z W : Type}

def zip : (ms : List ℝ) → (X → Y → Z) → Tree X ms → Tree Y ms → Tree Z ms
  | [], f, x, y => f x y
  | _::ms, f, μ, ν =>
    Law.bind₂ (X := Tree X ms) (Y := Tree Y ms) μ ν (zip ms f)

theorem zip_push (ms : List ℝ) (f : X → Y → Z) (g : Z → W)
    (x : Tree X ms) (y : Tree Y ms) :
    push ms g (zip ms f x y) = zip ms (fun a b => g (f a b)) x y := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Law (Tree X ms) at x
    change Law (Tree Y ms) at y
    rw [push,zip,zip]
    apply Law.eq (Law.canon_map ..) (Law.canon_bind₂ ..)
    intro h
    simp only [Law.map_avg, Law.bind₂_avg, ih]

theorem zip_left (ms : List ℝ) (f : X → Y) (g : Y → Z → W)
    (x : Tree X ms) (z : Tree Z ms) :
    zip ms g (push ms f x) z = zip ms (fun a b => g (f a) b) x z := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Law (Tree X ms) at x
    change Law (Tree Z ms) at z
    rw [push,zip,zip]
    apply Law.eq (Law.canon_bind₂ ..) (Law.canon_bind₂ ..)
    intro h
    simp only [Law.map_avg, Law.bind₂_avg, ih]

theorem zip_right (ms : List ℝ) (f : Y → Z) (g : X → Z → W)
    (x : Tree X ms) (y : Tree Y ms) :
    zip ms g x (push ms f y) = zip ms (fun a b => g a (f b)) x y := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Law (Tree X ms) at x
    change Law (Tree Y ms) at y
    rw [push,zip,zip]
    apply Law.eq (Law.canon_bind₂ ..) (Law.canon_bind₂ ..)
    intro h
    simp only [Law.map_avg, Law.bind₂_avg, ih]

theorem zip_pair (ms : List ℝ) (x : Tree X ms) (y : Tree Y ms) :
    zip ms Prod.mk x y = product ms x y := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [zip,product]
    simp only [show zip (X := X) (Y := Y) ms Prod.mk = product ms from funext
      (fun a => funext (ih a))]

theorem zip_swap (ms : List ℝ) (f : X → Y → X) (g : X → Z → X)
    (hf : ∀ a b c, g (f a b) c = f (g a c) b)
    (x : Tree X ms) (y : Tree Y ms) (z : Tree Z ms) :
    zip ms g (zip ms f x y) z = zip ms f (zip ms g x z) y := by
  induction ms with
  | nil => exact hf x y z
  | cons m ms ih =>
    change Law (Tree X ms) at x
    change Law (Tree Y ms) at y
    change Law (Tree Z ms) at z
    rw [zip,zip,zip,zip]
    apply Law.eq (Law.canon_bind₂ ..) (Law.canon_bind₂ ..)
    intro h
    simp only [Law.bind₂_avg,ih]
    exact x.congr fun i => Law.swap y z _

theorem value_zip (ms : List ℝ) (f : X → Y → Z) (G : Z → ℝ)
    (x : Tree X ms) (y : Tree Y ms) :
    value ms G (zip ms f x y) = value ms (fun p => G (f p.1 p.2)) (product ms x y) := by
  rw [← value_push ms G (fun p : X × Y => f p.1 p.2),← zip_pair,zip_push]

abbrev Bundle (ms : List ℝ) (X : Type) := Law (Tree X ms)

def pair {ms : List ℝ} (f : X → Y → Z) (x : Bundle ms X) (y : Bundle ms Y) : Bundle ms Z :=
  x.bind₂ y (zip ms f)

def liftMap {ms : List ℝ} (f : X → Y) (x : Bundle ms X) : Bundle ms Y :=
  x.map (push ms f)

theorem pair_left {ms : List ℝ} (f : X → Y) (g : Y → Z → W)
    (x : Bundle ms X) (z : Bundle ms Z) :
    pair g (liftMap f x) z = pair (fun a b => g (f a) b) x z := by
  apply Law.eq (Law.canon_bind₂ ..) (Law.canon_bind₂ ..)
  intro h
  simp only [liftMap,Law.bind₂_avg,Law.map_avg,zip_left]

theorem pair_right {ms : List ℝ} (f : Y → Z) (g : X → Z → W)
    (x : Bundle ms X) (y : Bundle ms Y) :
    pair g x (liftMap f y) = pair (fun a b => g a (f b)) x y := by
  apply Law.eq (Law.canon_bind₂ ..) (Law.canon_bind₂ ..)
  intro h
  simp only [liftMap,Law.bind₂_avg,Law.map_avg,zip_right]

theorem pair_swap {ms : List ℝ} (f : X → Y → X) (g : X → Z → X)
    (hf : ∀ a b c, g (f a b) c = f (g a c) b)
    (x : Bundle ms X) (y : Bundle ms Y) (z : Bundle ms Z) :
    pair g (pair f x y) z = pair f (pair g x z) y := by
  apply Law.eq (Law.canon_bind₂ ..) (Law.canon_bind₂ ..)
  intro h
  simp only [pair,Law.bind₂_avg,zip_swap ms f g hf]
  exact x.congr fun i => Law.swap y z _

def rootValue {ms : List ℝ} (F : X → ℝ) (x : Bundle ms X) : ℝ :=
  x.avg (value ms F)

theorem root_pair {ms : List ℝ} (f : X → Y → Z) (G : Z → ℝ)
    (x : Bundle ms X) (y : Bundle ms Y) :
    rootValue G (pair f x y) = x.avg (fun a => y.avg (fun b =>
      value ms (fun p => G (f p.1 p.2)) (product ms a b))) := by
  simp only [rootValue,pair,Law.bind₂_avg,value_zip]

end
end OddSpin.Boolean
