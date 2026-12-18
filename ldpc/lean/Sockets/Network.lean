module
public import Sockets.Rows

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

/-- Each slot reports a function of its own variable. -/
def wire (M : Model S Q k) (x : Wire n k) (z : Config S n) := M.port x.2 (z x.1)

def readRow (M : Model S Q k) (e : Design n tag) (r : Fin n) (z : Config S n) (i : Fin k) :=
  wire M (e.val (r,i)) z

def observed (M : Model S Q k) (r : Fin n) : Rate (Config S n) :=
  pull M.localObs fun z => z r

def atRow (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag) (r : Fin n) :=
  pull (rowChannel M.factor (A r)) (readRow M e r)

def network (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag) :=
  stack (observed M) ⋆ₛ stack (atRow M A e)

def totalGain (M : Model S Q k) (tag : Fin k → Y) (A : Sheet Q k n) :=
  (wireLaw n tag).E fun e => gain (network M A e) (iid M.prior n)

def density (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) :=
  totalGain M tag (fun _ : Fin n => .live) / n

def instanceGain [Nonempty S] [NeZero n] (M : Model S Q k) (A : Sheet Q k n)
    (j : ℕ) (e : Design n tag) :=
  gain (pinsAt (network M A e) j) (iid M.prior n)

def pinTotal [Nonempty S] [NeZero n] (M : Model S Q k) (tag : Fin k → Y)
    (A : Sheet Q k n) (N : ℕ) :=
  grid N fun j => (wireLaw n tag).E (instanceGain M A j)

def netBound (k n : ℕ) (b : ℝ) := roof k b ^ n * roof k b ^ n

theorem atRow_empty (M : Model S Q k) (e : Design n tag) (hr : r ∈ free A) :
    atRow M A e r = skipObs := by
  rw [atRow,mem_free.mp hr]
  rfl

theorem read_fixed (M : Model S Q k) (e : Design n tag) (h : ∀ i, σ.val (r,i) = (r,i)) :
    readRow M (e*σ) r = readRow M e r := by
  funext z i
  rw [readRow,readRow,deck_mul,h]

theorem net_fixed (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag)
    (h : ∀ x, x.1 ∉ free A → σ.val x = x) : network M A (e*σ) = network M A e := by
  unfold network
  congr 2
  funext r
  by_cases hr : r ∈ free A
  · rw [atRow_empty _ _ hr,atRow_empty _ _ hr]
  rw [atRow,atRow,read_fixed M e (fun i => h (r,i) hr)]

variable [DecidableEq Y]

structure Ready (M : Model S Q k) (tag : Fin k → Y) (b : ℝ) : Prop where
  loc : Block M.localObs b
  fac : Block M.factor b
  labels : (Fintype.card S:ℝ) ≤ b
  routing : M.routing = routes tag

namespace Ready

theorem sound (h : Ready M tag b) : Sound M b :=
  ⟨h.loc.toChan,h.fac.toChan,h.routing.symm ▸ routes_sym tag⟩

theorem ge (h : Ready M tag b) : 1 ≤ b := h.loc.ge

theorem top (h : Ready M tag b) : 1 ≤ roof k b := h.ge.trans (roof_ge _ h.ge)

theorem site (h : Ready M tag b) (r : Fin n) : Block (observed M r) (roof k b) :=
  (h.loc.map _).wider (roof_ge _ h.ge)

theorem row (h : Ready M tag b) (l : Legal A b) (e : Design n tag) (r : Fin n) :
    Block (atRow M A e r) (roof k b) := (row_block (l r) h.fac).map _

theorem net (h : Ready M tag b) (l : Legal A b) (e : Design n tag) :
    Block (network M A e) (netBound k n b) :=
  (stack_block h.top h.site).times (stack_block h.top (h.row l e))

theorem net_noise (h : Ready M tag b) (l : Legal A b) (e : Design n tag) :
    Noise (network M A e) (n*(2*roof k b)^2 + n*(2*roof k b)^2) :=
  Noise.times (stack_block h.top h.site) (stack_block h.top (h.row l e))
    (noise_stack h.top h.site) (noise_stack h.top (h.row l e))

theorem pin [Nonempty S] [NeZero n] (h : Ready M tag b) :
    Block (disclosure S n) (roof k b) :=
  (disclosure_block S n).wider (h.labels.trans (roof_ge k h.ge))

end Ready
end
end Sockets

