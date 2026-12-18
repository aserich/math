module
public import Profiles.Stability
public import Sockets.TypedInfo
public import Sockets.TypedBoundary

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z W P R : Type}

variable [Fintype Q] {a : X → Owner T Q b} {r : Y → Check T Q b}
  {a' : Z → Owner T Q b} {r' : W → Check T Q b} {t : S → T} {u : R → T}

theorem slots_batch [Fintype X] [Fintype Y] (e : X ≃ Y) (d : Y → Slots T) :
    loadBy (d ∘ e) = loadBy d := by
  let f := onPins (d := d ∘ e) (e := d) e.toEmbedding (fun _ => rfl)
  have hc : Fintype.card (Pins (d ∘ e)) = Fintype.card (Pins d) := by
    simp only [Pins,Fintype.card_sigma,Fintype.card_fin]
    exact e.sum_comp (fun i => (d i).degree)
  exact (funext (count_of_eq (e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective,hc⟩))
      (t := colors (d ∘ e)) (u := colors d)
      (onPins_tag (d := d ∘ e) (e := d) e.toEmbedding (fun _ => rfl)))).symm

/-- An integer profile with matched tag totals. Independent repetitions
    use one joint uniform matching across all copies in each tag. -/
structure Packet (T Q : Type) [Fintype Q] (b : ℝ) where
  d : ℕ
  m : ℕ
  k : ℕ
  a : Fin d → Owner T Q b
  r : Fin m → Check T Q b
  t : Fin k → T
  wiring : Plan a r t

namespace Packet

theorem make [Fintype X] [Fintype Y] (a : X → Owner T Q b) (r : Y → Check T Q b)
    (h : loadBy (Owner.toSlots ∘ a) = loadBy (Check.toSlots ∘ r)) :
    ∃ B : Packet T Q b, count B.a = count a ∧ count B.r = count r ∧
      count B.t = loadBy (Owner.toSlots ∘ a) := by
  let l := (Fintype.equivFin X).symm
  let w := (Fintype.equivFin Y).symm
  let d := Owner.toSlots ∘ a ∘ l
  let e := Check.toSlots ∘ r ∘ w
  have hd : loadBy d = loadBy (Owner.toSlots ∘ a) := slots_batch l (Owner.toSlots ∘ a)
  have he : loadBy e = loadBy (Check.toSlots ∘ r) := slots_batch w (Check.toSlots ∘ r)
  let c := Fintype.equivFin (Pins d)
  let t := colors d ∘ c.symm
  have hv : Names d t := ⟨c,fun i => congrArg (colors d) (c.symm_apply_apply i)⟩
  have hf : loadBy e = count t := he.trans (h.symm.trans (hd.symm.trans hv.count_eq.symm))
  obtain ⟨g,hg⟩ := labels_equiv hf
  let B : Packet T Q b := ⟨_,_,_,a ∘ l,r ∘ w,t,⟨hv,⟨g,hg⟩⟩⟩
  exact ⟨B,(funext (count_of_eq (e := l) (u := a) (t := a ∘ l) (fun _ => rfl))).symm,
    (funext (count_of_eq (e := w) (u := r) (t := r ∘ w) (fun _ => rfl))).symm,
    hv.count_eq.trans hd⟩

variable (B : Packet T Q b)

def sameRow (n : ℕ) {d : X → Slots T} (p : Names d t) :
    Names (fun i : Fin n × X => d i.2) (fun i : Fin n × S => t i.2) where
  number :=
    { toFun := fun z => (z.1.1,p.number ⟨z.1.2,z.2⟩)
      invFun := fun z => ⟨(z.1,(p.number.symm z.2).1),(p.number.symm z.2).2⟩
      left_inv := fun z => congrArg
        (fun x : Pins d => (⟨(z.1.1,x.1),x.2⟩ : Pins (fun i : Fin n × X => d i.2)))
        (p.number.symm_apply_apply ⟨z.1.2,z.2⟩)
      right_inv := by rintro ⟨i,x⟩; simp }
  tag := fun z => p.tag ⟨z.1.2,z.2⟩

def expand (n : ℕ) : Plan (fun x : Wire n B.d => B.a x.2)
    (fun y : Wire n B.m => B.r y.2) (kind n B.t) :=
  ⟨sameRow n B.wiring.vars,sameRow n B.wiring.rows⟩

def cost (q : Quantity) (n : ℕ) := (B.expand n).average q

end Packet

end
end Profiles

