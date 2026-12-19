module

public import Capacity.Network
public import Capacity.Scores

/-! Synchronous sum-product. Each shortening contributes a unary
indicator, applied together with the local likelihood. Each final belief uses the entire site, including every check reply. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net
variable {ι : Type} (N : Net ι)

abbrev Inputs (R : Type) := N.Loc → N.P.Visible → R
abbrev Mail (R : Type) := N.Edges (B₂ → R)

/-- The locally admissible values. Every predicate is fixed by the code. -/
structure Screen where
  visible : N.Loc → N.P.Visible → Bool
  hidden : N.Loc → N.P.Punct → B₂ → Bool

def bare : N.Screen := ⟨fun _ _ ↦ true,fun _ _ _ ↦ true⟩

def screen {R : Type} [Zero R] (e : N.Screen) (L : N.Inputs R) : N.Inputs R :=
  fun l u ↦ if e.visible l u then L l u else 0

def hiddenWeight {R : Type} [Zero R] [One R] (e : N.Screen)
    (l : N.Loc) (j : N.P.Punct) (b : B₂) : R :=
  if e.hidden l j b then 1 else 0

def pin (w : N.Sheet) : N.Sheet := fun l ↦ if N.F.free l.1 then 0 else w l

def view (x : N.Edges B₂) : N.Sheet :=
  fun l ↦ (fun j ↦ x l j.1 true (j.2,0),fun j ↦ x l j.1 false ((N.P.split j.1).symm (j.2,0)))

@[simp] theorem view_bits (w : N.Sheet) : N.view (N.tapped w) = w := by
  funext l
  simp [view,tapped,Layout.bit]

variable {R : Type} [CommSemiring R] (norm : (B₂ → R) → B₂ → R)

def startMsg (p : N.Sheet) : N.Mail R :=
  fun l i q a ↦ norm fun b ↦ if N.F.free l.1 then 1
    else if b = N.tapped p l i q a then 1 else 0

def checkMsg (K : N.Keys) (σ : N.Rows) (x : N.Mail R) : N.Mail R :=
  let v := N.toChecks K x
  fun l i q a ↦ norm (BP.rawRow (σ l ⟨i,a.1⟩) fun j : {p : Port // p ≠ (q,a.2)} ↦
    N.readRow v l ⟨i,a.1⟩ j.val)

def visibleMsg [Fintype ι] [DecidableEq ι] (L : N.Inputs R) (y : N.Mail R)
    (l : N.Loc) (j : N.P.VPort) :=
  norm (BP.rawSite (N.P.read j) (fun u : {u : N.P.VPort // u ≠ j} ↦ N.P.read u) (L l)
    fun u ↦ y l u.val.1.1 true (u.val.1.2,u.val.2))

def hiddenMsg (e : N.Screen) (y : N.Mail R) (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) (j : N.P.Inner) :=
  norm (BP.rawSite id (fun _ : {u : N.P.Inner // u ≠ j} ↦ id) (N.hiddenWeight e l ⟨i,m⟩)
    fun u ↦ y l i false ((N.P.split i).symm (m,u.val)))

variable [Fintype ι] [DecidableEq ι]

def siteMsg (e : N.Screen) (p : N.Sheet) (L : N.Inputs R) (y : N.Mail R) : N.Mail R :=
  fun l i q a ↦ if N.F.free l.1 then
    if q then N.visibleMsg norm (N.screen e L) y l (N.P.socket i a)
    else N.hiddenMsg norm e y l i (N.P.split i a).1 (N.P.split i a).2
    else N.startMsg norm p l i q a

def decode (e : N.Screen) (K : N.Keys) (σ : N.Rows) (p : N.Sheet) (L : N.Inputs R) : ℕ → N.Mail R
  | 0 => N.startMsg norm p
  | t+1 => N.siteMsg norm e p L (N.toSites K (N.checkMsg norm K σ (decode e K σ p L t)))

def extrinsic (e : N.Screen) (K : N.Keys) (σ : N.Rows) (p : N.Sheet) (L : N.Inputs ℝ) :=
  N.decode BP.normalize e K σ p L

def fullVisible (L : N.Inputs R) (y : N.Mail R) (l : N.Loc) (j : N.P.VPort) :=
  norm (BP.rawSite (N.P.read j) N.P.read (L l)
    fun k ↦ y l k.1.1 true (k.1.2,k.2))

def fullHidden (e : N.Screen) (y : N.Mail R) (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) :=
  norm (BP.rawSite id (fun _ : N.P.Inner ↦ id) (N.hiddenWeight e l ⟨i,m⟩)
    fun k ↦ y l i false ((N.P.split i).symm (m,k)))

def finalSite (e : N.Screen) (p : N.Sheet) (L : N.Inputs R) (y : N.Mail R) : N.Mail R :=
  fun l i q a ↦ if N.F.free l.1 then
    if q then N.fullVisible norm (N.screen e L) y l (N.P.socket i a)
    else N.fullHidden norm e y l i (N.P.split i a).1
    else N.startMsg norm p l i q a

/-- At the last site pass no incoming socket is excluded. -/
def posterior (e : N.Screen) (K : N.Keys) (σ : N.Rows) (p : N.Sheet) (L : N.Inputs R) :
    ℕ → N.Mail R
  | 0 => N.startMsg norm p
  | t+1 => N.finalSite norm e p L (N.toSites K (N.checkMsg norm K σ (N.decode norm e K σ p L t)))

def decide (x : N.Mail ℝ) : N.Sheet :=
  N.view (fun l i q a ↦ Ch.decideBit (x l i q a))

def weights (Q : Ch N.P.Visible) (Y : N.Loc → Q.Y) : N.Inputs ℝ :=
  fun l a ↦ Q.law a (Y l)

def output (e : N.Screen) (K : N.Keys) (d : N.Sheet) (t : ℕ) (Q : Ch N.P.Visible)
    (Y : N.Loc → Q.Y) : N.Sheet :=
  N.decide (N.posterior BP.normalize e K (N.syndrome K d) (N.pin d) (N.weights Q Y) t)

omit [Fintype ι] [DecidableEq ι] in
theorem start_public (w : N.Sheet) (l : N.Loc) (hl : ¬ N.F.free l.1)
    (i : ι) (q : Bool) (a : N.P.Label i) :
    N.startMsg BP.normalize (N.pin w) l i q a = BP.fixed (N.tapped w l i q a) := by
  simp [startMsg,hl,tapped,pin,BP.fixed]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem start_cold (w : N.Sheet) (l : N.Loc) (hl : N.F.free l.1)
    (i : ι) (q : Bool) (a : N.P.Label i) :
    N.startMsg BP.normalize (N.pin w) l i q a = BP.quiet := by
  simp [startMsg,hl,BP.quiet]

end Net
end
end Capacity

