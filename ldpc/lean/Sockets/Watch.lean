module
public import Sockets.Trace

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

def liftSlot (x : Wire n k) : Wire (n+1) k := (x.1.succ,x.2)

def watch {X : Type} (w : I → X) (x : X) (i : Option I) := i.elim x w

omit [NeZero n] [DecidableEq Y] [Fintype I] [DecidableEq I] in
theorem watch_inj (h : Function.Injective s) (hx : ∀ i, x ≠ s i) :
    Function.Injective (watch s x) := by
  intro i j
  cases i <;> cases j <;> simp [watch,hx,Ne.symm (hx _),h.eq_iff]

def movement (M : Model S Q k) (x : Wire n k) (z : Record S n tag) :=
  diff (cell M z.2.1 (z.1.val x)) (cell M z.2.2 (liftSlot (z.1.val x)))

omit [DecidableEq Y] [Nonempty S] [NeZero n] in
theorem shift_insert (p : Dist S) (M : Model S Q k) (w : I → Wire n k)
    (x : Wire n k) (g : Block G a) (q : Dist (Config S n)) (μ : Fin k → Trial Q) :
    atomicOut (adjoin p q) (pull G (insertMap M w)) (fun u =>
      diff (cell M q x) (cell M u (liftSlot x))) =
      shiftFee p G μ (collect M q (watch w x)) := by
  let α := insertMap M (watch w x)
  let f (z : Dist (S × (Option I → Q))) :=
    diff (cell M q x) (z.image spare)
  have hc : Continuous f := diff_ct.comp (continuous_const.prodMk (Dist.image_ct spare))
  have he (u : Dist (Config S (n+1))) :
      cell M u (liftSlot x) = (u.image α).image spare :=
    (u.image_comp α spare).symm
  have hh : sparePrior (collect M q (watch w x)) = cell M q x :=
    q.image_comp (select M (watch w x)) (fun z => z none)
  simp only [he]
  refine ((g.map (insertMap M w)).atomicOut_eq _ (f := fun u => f (u.image α))
    (hc.comp (Dist.image_ct α))).trans ?_
  refine ((g.map prune).pull_out (adjoin p q) α hc).trans ?_
  rw [show (adjoin p q).image α = _ from insert_dist p M _ _,shiftFee,hh]

theorem Ready.move_eq (l : Ready M tag b) (v : Legal A b) (hA : (free A).Nonempty)
    (s : I → Wire n k) (x : Wire n k) (g : Block G a) :
    traceLaw M tag A N s G (movement M x) =
      panel M tag hA N (watch s x) (shiftFee M.prior G) := by
  refine l.trace_panel v hA s G (watch s x) (shiftFee_ct M.prior g k) fun e q => ?_
  have hw : e.val ∘ watch s x = watch (e.val ∘ s) (e.val x) :=
    funext fun i => by cases i <;> rfl
  rw [hw]
  exact shift_insert M.prior M (e.val ∘ s) (e.val x) g q (population M hA e q)

theorem Ready.move_bound (l : Ready M tag b) (v : Legal A b) (hA : (free A).Nonempty)
    (g : Block G a) (hs : Function.Injective s) (hd : ∀ i, (s i).1 ∈ free A)
    (hδ : δ*n ≤ (free A).card) (hx : x.1 ∈ free A) (hn : ∀ i, x ≠ s i)
    (hf : Fits M tag n N b δ ε (shiftFee M.prior G)) :
    traceLaw M tag A N s G (movement M x) ≤ ε := by
  have hw : ∀ i, (watch s x i).1 ∈ free A := by
    intro i
    cases i
    · exact hx
    exact hd _
  have hh := (abs_le.mp (hf A v hδ hA _ (watch_inj hs hn) hw)).2
  simp only [sampled,splitLaw,shiftFee_zero M.prior g,av_const,Dist.const,sub_zero] at hh
  rw [l.move_eq v hA s x g]
  exact hh

end
end Sockets

