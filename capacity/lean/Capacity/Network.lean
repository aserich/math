module

public import Capacity.Ring
public import Capacity.Cones

/-! A reversible socket permutation. Each middle vertex chooses one
cyclic section offset and one reflection for each sender. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Layout
variable {ι : Type} (P : Layout ι)

abbrev Palette := Bool × P.Wire
abbrev Batch := P.Visible × (P.Punct → B₂)
def split (i : ι) : P.Label i ≃ Fin (P.k i) × P.Inner :=
  Fintype.equivOfCardEq (by rw [card_label,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,P.sockets])

def vent (j : P.VPort) : P.Palette := (false,j.1,true,j.2)
def hidden (i : ι) (m : Fin (P.k i)) (j : P.Inner) : P.Palette :=
  (false,P.rowSocket i false ((P.split i).symm (m,j)))
def start (i : ι) (q : Bool) (a : P.Label i) : P.Palette := (false,P.rowSocket i q a)
def finish (i : ι) (q : Bool) (a : P.Label i) : P.Palette := (true,P.rowSocket i q a)
def atRow (i : ι) (k : Fin (P.n i)) (j : Port) : P.Palette := (true,⟨i,k⟩,j)

theorem vent_inj : Function.Injective P.vent := by
  rintro ⟨j,a⟩ ⟨j',a'⟩ he
  exact Prod.ext (congrArg (fun z ↦ z.2.1) he) (congrArg (fun z ↦ z.2.2.2) he)

theorem start_inj (i : ι) (q : Bool) : Function.Injective (P.start i q) := by
  rintro ⟨j,a⟩ ⟨j',a'⟩ he
  simpa [start,rowSocket] using he

theorem hidden_inj (i : ι) (m : Fin (P.k i)) : Function.Injective (P.hidden i m) := by
  intro a b he
  exact congrArg Prod.snd ((P.split i).symm.injective (P.start_inj i false he))

theorem atRow_inj (i : ι) (k : Fin (P.n i)) : Function.Injective (P.atRow i k) :=
  fun _ _ he ↦ congrArg (fun z ↦ z.2.2) he

theorem cross (i : ι) (q : Bool) (a b : P.Label i) : P.start i q a ≠ P.finish i q b :=
  fun he ↦ Bool.false_ne_true (congrArg Prod.fst he)

def bit (w : P.Batch) (i : ι) (q : Bool) (a : P.Label i) : B₂ :=
  if q then w.1 ⟨i,a.1⟩ else w.2 ⟨i,(P.split i a).1⟩

end Layout

structure Net (ι : Type) where
  P : Layout ι
  F : Band
  depth : ℕ
  H : Cover P.Palette depth

namespace Net
variable {ι : Type} (N : Net ι)
abbrev Loc := N.F.Z × N.H.G
abbrev Key := N.F.J × ((i : ι) → N.P.Label i)
abbrev Keys := N.H.G → N.Key
abbrev Slot (i : ι) := N.Loc × N.P.Label i
abbrev Sheet := N.Loc → N.P.Batch
abbrev Rows := N.Loc → N.P.Visible
abbrev Edges (D : Type) := N.Loc → (i : ι) → Bool → N.P.Label i → D

def next (i : ι) (q : Bool) (z : N.F.Z) (g : N.H.G)
    (a : N.P.Label i) (v : N.Key) : N.Slot i :=
  ((N.F.center z v.1,N.H.go (N.P.finish i q (v.2 i - a)) g),v.2 i - a)

def prev (i : ι) (q : Bool) (z : N.F.Z) (g : N.H.G)
    (a : N.P.Label i) (v : N.Key) : N.Slot i :=
  ((N.F.source z v.1,N.H.go (N.P.start i q (v.2 i - a)) g),v.2 i - a)

def forward (K : N.Keys) (i : ι) (q : Bool) (u : N.Slot i) : N.Slot i :=
  let g := N.H.go (N.P.start i q u.2) u.1.2
  N.next i q u.1.1 g u.2 (K g)

def reverse (K : N.Keys) (i : ι) (q : Bool) (u : N.Slot i) : N.Slot i :=
  let g := N.H.go (N.P.finish i q u.2) u.1.2
  N.prev i q u.1.1 g u.2 (K g)

@[simp] theorem reverse_forward (K : N.Keys) (i : ι) (q : Bool) (u : N.Slot i) :
    N.reverse K i q (N.forward K i q u) = u := by
  simp [reverse,forward,next,prev]

@[simp] theorem forward_reverse (K : N.Keys) (i : ι) (q : Bool) (u : N.Slot i) :
    N.forward K i q (N.reverse K i q u) = u := by
  simp [reverse,forward,next,prev]

def wire (K : N.Keys) (i : ι) (q : Bool) : Equiv.Perm (N.Slot i) :=
  ⟨N.forward K i q,N.reverse K i q,N.reverse_forward K i q,N.forward_reverse K i q⟩

def tapped (w : N.Sheet) : N.Edges B₂ := fun l ↦ N.P.bit (w l)

def toChecks {D : Type} (K : N.Keys) (x : N.Edges D) : N.Edges D :=
  fun l i q a ↦
    let u := N.reverse K i q (l,a)
    x u.1 i q u.2

def toSites {D : Type} (K : N.Keys) (x : N.Edges D) : N.Edges D :=
  fun l i q a ↦
    let u := N.forward K i q (l,a)
    x u.1 i q u.2

theorem toSites_checks {D : Type} (K : N.Keys) (x : N.Edges D) :
    N.toSites K (N.toChecks K x) = x := by
  funext l i q a
  change (fun u : N.Slot i ↦ x u.1 i q u.2) (N.reverse K i q (N.forward K i q (l,a))) = _
  rw [reverse_forward]

def readRow {D : Type} (x : N.Edges D) (l : N.Loc) (j : N.P.Coord) (p : Port) : D :=
  x l j.1 p.1 (j.2,p.2)

def syndrome (K : N.Keys) (w : N.Sheet) : N.Rows :=
  fun l j ↦ Ch.par (N.readRow (N.toChecks K (N.tapped w)) l j)

theorem target (K : N.Keys) (w : N.Sheet) (l : N.Loc) (j : N.P.Coord) (p : Port) :
    N.syndrome K w l j =
      N.readRow (N.toChecks K (N.tapped w)) l j p +
      Ch.par (fun t : {t : Port // t ≠ p} ↦ N.readRow (N.toChecks K (N.tapped w)) l j t) := by
  unfold syndrome Ch.par
  rw [← Finset.sum_subtype (Finset.univ.erase p)
    (show ∀ x,x ∈ Finset.univ.erase p ↔ x ≠ p from by simp)
    (N.readRow (N.toChecks K (N.tapped w)) l j)]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

end Net
end
end Capacity

