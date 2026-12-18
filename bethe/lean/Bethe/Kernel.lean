module
public import Bethe.Processing

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Dist
theorem image_apply (p : Dist X) {f : X → Y} (hf : Function.Injective f) (i : X) :
    p.image f (f i) = p i := by
  change (∑ j, p j * if f j = f i then 1 else 0) = _
  simp [hf.eq_iff]

theorem image_entropy (p : Dist X) {f : X → Y} (hf : Function.Injective f) :
    (p.image f).H = p.H := by
  rw [H_eq,image_E,H_eq];simp only [p.image_apply hf]

def bind (p : Dist X) (q : X → Dist Y) : Dist Y :=
  ⟨fun i => p.E (fun x => q x i), fun i => p.nonneg fun x => (q x).nn i,by
    rw [← p.sum univ (fun x i => q x i)]
    simp⟩

theorem bind_apply (p : Dist X) (q : X → Dist Y) (i : Y) :
    p.bind q i = p.E (fun x => q x i) := rfl

theorem bind_E (p : Dist X) (q : X → Dist Y) (f : Y → ℝ) :
    (p.bind q).E f = p.E (fun x => (q x).E f) := by
  change (∑ i, p.E (fun x => q x i) * f i) = p.E (fun x => ∑ i, q x i * f i)
  simp only [← Dist.right,Dist.sum]

theorem bind_yes (p : Dist X) (q : X → Dist Y) (f : Y → Bool) :
    (p.bind q).yes f = p.E (fun x => (q x).yes f) := p.bind_E _ _

theorem support_find (p : Dist X) {f : X → ℝ} (h : 0 < p.E f) : ∃ x, 0 < p x ∧ 0 < f x := by
  by_contra! hn
  refine (not_le.mpr h) (sum_nonpos ?_)
  intro i _
  rcases (p.nn i).eq_or_lt with hi|hi
  · simp [← hi]
  exact mul_nonpos_of_nonneg_of_nonpos hi.le (hn i hi)

theorem image_support (p : Dist X) {f : X → Y} {i : Y} (h : 0 < p.image f i) :
    ∃ x, 0 < p x ∧ f x = i := by
  obtain ⟨x,hx,hh⟩ := p.support_find (f:=fun j => if f j = i then 1 else 0) h
  exact ⟨x,hx,of_not_not fun h' => by simp [h'] at hh⟩

theorem boolean (p : Dist X) (f : X → Bool) (g : Bool → ℝ) :
    p.E (fun i => g (f i)) = mean (p.yes f) g := by
  have he (i : X) : g (f i) = up (f i) * g true + (1-up (f i)) * g false := by
    cases f i <;> simp [up]
  rw [p.eq he,add,right,right,sub,const];rfl

end Dist

/-- The pair of spins followed by the open-edge bit. -/
abbrev Obs := (Bool × Bool) × Bool

def tagged (a : Bool) (p : Dist (Bool × Bool)) : Dist Obs := p.image fun z => (z,a)
def diagonal (p : Dist Bool) := p.image fun i => (i,i)

theorem tagged_H (a : Bool) (p : Dist (Bool × Bool)) : (tagged a p).H = p.H :=
  p.image_entropy fun _ _ h => (Prod.mk.inj h).1

theorem diagonal_H {x : ℝ} (h : UnitProb x) : (diagonal (coin x h)).H = Bethe.h x := by
  rw [diagonal,Dist.image_entropy _ (fun _ _ h => (Prod.mk.inj h).1),Dist.H,Fintype.sum_bool];rfl

theorem yes_coin {x : ℝ} (hx : UnitProb x) : (coin x hx).E up = x := by
  simp [coin,Dist.E,up]

theorem yes_right (x : ℝ) : mean x up = x := by simp [mean,up]

def Obs.first (z : Obs) := z.1.1
def Obs.second (z : Obs) := z.1.2
def Obs.bit (z : Obs) := z.2

theorem tagged_yes (a : Bool) (p : Dist (Bool × Bool)) : (tagged a p).yes Obs.bit = up a := by
  rw [tagged,Dist.yes,Dist.image_E];exact p.const (up a)

end
end Bethe
