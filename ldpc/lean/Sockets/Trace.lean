module
public import Sockets.Spare

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Trial (Config S n)}
  {J : Type} [Fintype J] [DecidableEq J] {T : I → Dist (Wire n k)}
variable [DecidableEq Y] {hA : (free A).Nonempty} {s : I → Wire n k}

variable [Fintype Q] [Nonempty S] {h η : ℝ} {μ ν : Fin k → Trial Q} {w : I → Wire n k}
  {G : Rate (S × (I → Q))} {f : (Fin k → Trial Q) → Dist (I → Q) → ℝ}
  {U : (Fin k → Trial Q) → Dist S → ℝ}

variable [NeZero n] [NeZero N] {q' : Dist (Config S (n+1))} {x : Wire n k}

def atomicOut {X : Type} [Fintype X] (p : Dist X) (L : Rate X) :=
  push (planted p L) (revise p)

omit [DecidableEq Y] in
theorem Block.atomicOut {X : Type} [Fintype X] {L : Rate X} (l : Block L a) (p : Dist X) :
    Atomic (Sockets.atomicOut p L) := (l.plant p).comp _

omit [DecidableEq Y] in
theorem Block.atomicOut_eq {X : Type} [Fintype X] {L : Rate X} (l : Block L a) (p : Dist X)
    {f : Dist X → ℝ} (hf : Continuous f) :
    Sockets.atomicOut p L f = av (out p L) f := (l.post p hf).symm

def finiteLaw (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag) (N : ℕ) :
    Eval (Dist (Config S n)) :=
  fun f => grid N fun j => atomicOut (iid M.prior n) (pinsAt (network M A e) j) f

omit [Fintype Q] [DecidableEq Y] in
theorem finiteLaw_E (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag) (N : ℕ) [NeZero N]
    (f : Dist (Config S n) → ℝ) :
    finiteLaw M A e N f =
      (uni N).E fun j => atomicOut (iid M.prior n) (pinsAt (network M A e) j) f := grid_fin _ _

omit [Fintype Q] in
theorem Ready.finiteLaw_atomic (r : Ready M tag b) (v : Legal A b)
    (e : Design n tag) (N : ℕ) [NeZero N] : Atomic (finiteLaw M A e N) := by
  rw [funext (finiteLaw_E M A e N)]
  exact Atomic.bind (uni N) (U := fun j => atomicOut _ (pinsAt (network M A e) j))
    fun j => ((r.net v e).pin j).atomicOut _

omit [Fintype Q] in
theorem Ready.finiteLaw_eq (r : Ready M tag b) (v : Legal A b)
    (e : Design n tag) {f : Dist (Config S n) → ℝ} (hf : Continuous f) :
    finiteLaw M A e N f = av (netLaw M A e N) f := by
  unfold netLaw scattered
  rw [av_gridLaw _ _ _ hf]
  exact grid_eq fun j _ => ((r.net v e).pin j).atomicOut_eq _ hf

abbrev Record (S : Type) [Fintype S] (n : ℕ) {k : ℕ} (tag : Fin k → Y) :=
  Design n tag × Dist (Config S n) × Dist (Config S (n+1))

/-- The joint law of the design, posterior before insertion and posterior after. -/
def traceLaw (M : Model S Q k) (tag : Fin k → Y) (A : Sheet Q k n) (N : ℕ)
    (s : I → Wire n k) (G : Rate (S × (I → Q))) : Eval (Record S n tag) :=
  fun f => (wireLaw n tag).E fun e => finiteLaw M A e N fun q =>
    atomicOut (adjoin M.prior q) (pull G (insertMap M (e.val ∘ s))) fun u => f (e,q,u)

omit [Fintype I] [DecidableEq I] [Fintype Q] in
theorem Ready.trace_atomic (l : Ready M tag b) (v : Legal A b) (N : ℕ) [NeZero N]
    (s : I → Wire n k) (g : Block G a) :
    Atomic (traceLaw M tag A N s G) :=
  Atomic.bind (wireLaw n tag) (U := fun e => fun f => finiteLaw M A e N fun q =>
    atomicOut (adjoin M.prior q) (pull G (insertMap M (e.val ∘ s))) fun u => f (e,q,u))
    fun e => (l.finiteLaw_atomic v e N).seq (U := fun q =>
      push (atomicOut (adjoin M.prior q) (pull G (insertMap M (e.val ∘ s)))) (fun u => (e,q,u)))
      fun _ => ((g.map _).atomicOut _).comp _

def frozen (M : Model S Q k) (hA : (free A).Nonempty)
    (U : (Fin k → Trial Q) → Dist S → ℝ) (x : Record S n tag) :=
  U (population M hA x.1 x.2.1) (x.2.2.image fresh)

omit [Fintype I] [DecidableEq I] in
theorem Ready.trace_panel (l : Ready M tag b) (v : Legal A b)
    (hA : (free A).Nonempty) (s : I → Wire n k) (G : Rate (S × (I → Q)))
    {F : Record S n tag → ℝ} (t : J → Wire n k)
    {H : (Fin k → Trial Q) → Dist (J → Q) → ℝ} (hc : Continuous (Function.uncurry H))
    (h : ∀ (e : Design n tag) q, atomicOut (adjoin M.prior q) (pull G (insertMap M (e.val ∘ s)))
      (fun u => F (e,q,u)) = H (population M hA e q) (collect M q (e.val ∘ t))) :
    traceLaw M tag A N s G F = panel M tag hA N t H := by
  unfold traceLaw panel
  refine (wireLaw n tag).eq fun e => ?_
  simp only [h]
  exact l.finiteLaw_eq v e (f := fun q => H (population M hA e q) (collect M q (e.val ∘ t)))
    (hc.comp ((population_ct M hA e).prodMk (Dist.image_ct (select M (e.val ∘ t)))))


omit [NeZero n] [Nonempty S] [DecidableEq Y] in
theorem insert_atomic (p : Dist S) (M : Model S Q k) (w : I → Wire n k)
    (g : Block G a) (μ : Fin k → Trial Q) (q : Dist (Config S n))
    (hu : Continuous (Function.uncurry U)) :
    atomicOut (adjoin p q) (pull G (insertMap M w)) (fun u => U μ (u.image fresh)) =
      rootLook p G U μ (collect M q w) := by
  have hc : Continuous (fun u : Dist (Config S (n+1)) => U μ (u.image fresh)) :=
    hu.comp (continuous_const.prodMk (Dist.image_ct fresh))
  rw [(g.map _).atomicOut_eq _ hc]
  exact insert_out p M w g μ q hu

theorem Ready.frozen_eq (l : Ready M tag b) (v : Legal A b) (hA : (free A).Nonempty)
    (s : I → Wire n k) (g : Block G a) (hu : Continuous (Function.uncurry U)) :
    traceLaw M tag A N s G (frozen (tag := tag) M hA U) =
      panel M tag hA N s (rootLook M.prior G U) :=
  l.trace_panel v hA s G s (rootLook_ct M.prior g hu) fun e q =>
    insert_atomic M.prior M (e.val ∘ s) g (population M hA e q) q hu

end
end Sockets

