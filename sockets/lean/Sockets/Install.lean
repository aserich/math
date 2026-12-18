module
public import Sockets.Bundle

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable {V : Fin d → Rate (Config Q k)} {h : ℝ} {g : Fin d → Fin n}

def sources (g : Fin d → Fin n) : Wire d k → Wire n k := fun x => (g x.1,x.2)

theorem sources_inj (hg : Function.Injective g) : Function.Injective (sources (k := k) g) :=
  fun _ _ he => Prod.ext (hg (congrArg Prod.fst he)) (by have hz := congrArg Prod.snd he; exact hz)

structure Install (M : Model S Q k) (A A' : Sheet Q k n)
    (g : Fin d → Fin n) (V : Fin d → Rate (Config Q k)) : Prop where
  inj : Function.Injective g
  fresh : ∀ i, g i ∈ free A
  here : ∀ i, rowChannel M.factor (A' (g i)) = V i
  there : ∀ z, (∀ i, z ≠ g i) → A' z = A z

theorem Install.network_eq [DecidableEq Y] (I : Install M A A' g V) (r : Ready M tag b)
    (v : Legal A b) (v' : Legal A' b) (e : Design n tag) :
    network M A' e = network M A e ⋆ₛ
      pull (coupledRows V) (select M (e.val ∘ sources g)) := by
  let α (i : Fin d) := pull (V i) (readRow M e (g i))
  have he (i) : atRow M A' e (g i) = α i := by
    rw [atRow,I.here]
  have hh (i) : Block (α i) (roof k b) := he i ▸ r.row v' e (g i)
  have hz : stack (atRow M A' e) = stack (atRow M A e) ⋆ₛ stack α := by
    refine Bundle.place (r.row v e) (r.row v' e) hh I.inj ?_ ?_
    · intro i
      rw [atRow_empty _ _ (I.fresh i),skip_together,he]
    intro z h
    rw [atRow,atRow,I.there z h]
  rw [network,network,hz,together_assoc,coupledRows,pull_stack]
  rfl

variable [DecidableEq Y] [Nonempty S] [NeZero n]

theorem pinsAfter (L : Rate (Config S n)) (l : Block K b) (j : ℕ) :
    pinsAt (L ⋆ₛ K) j = pinsAt L j ⋆ₛ K := by
  rw [pinsAt,pinsAt,together_assoc,l.exchange ((disclosure_block S n).repeatN j),
    together_assoc]

theorem Ready.pay (r : Ready M tag b) (v : Legal A b)
    {V : Design n tag → Rate (Config S n)} (s : ∀ e, Block (V e) c)
    (he : ∀ e, network M A' e = network M A e ⋆ₛ V e) (e : Design n tag) (j : ℕ) :
    instanceGain M A' j e - instanceGain M A j e =
      av (lawAt M A e j) (gain (V e)) := by
  rw [instanceGain,instanceGain,he,pinsAfter _ (s e),((r.net v e).pin j).chain (s e).toChan,
    add_sub_cancel_left]
  rfl

theorem Ready.payment [NeZero N] (r : Ready M tag b) (v : Legal A b)
    {V : Design n tag → Rate (Config S n)} (s : ∀ e, Block (V e) c)
    (he : ∀ e, network M A' e = network M A e ⋆ₛ V e) :
    pinTotal M tag A' N - pinTotal M tag A N =
      (wireLaw n tag).E fun e => av (netLaw M A e N) (gain (V e)) := by
  have hh (e) : av (netLaw M A e N) (gain (V e)) =
      grid N (fun j => av (lawAt M A e j) (gain (V e))) :=
    av_gridLaw _ _ _ (s e).gain_ct
  simp only [hh,← r.pay v s he,pinTotal,← grid_sub]
  rw [uni_grid (wireLaw n tag) N (fun e j => instanceGain M A' j e - instanceGain M A j e)]
  simp only [Dist.sub]

variable [Fintype Q]

theorem Install.fee [NeZero N] (I : Install M A A' g V) (r : Ready M tag b)
    (v : Legal A b) (v' : Legal A' b) (hA : (free A).Nonempty)
    (hc : 1 ≤ c) (l : ∀ i, Block (V i) c) :
    pinTotal M tag A' N - pinTotal M tag A N =
      panel M tag hA N (sources g) (fun _ => gain (coupledRows V)) := by
  rw [r.payment v (V := fun e => pull (coupledRows V) (select M (e.val ∘ sources g)))
    (fun _ => (coupled_block hc l).map _) (I.network_eq r v v')]
  exact (wireLaw n tag).eq fun e => congrArg (av (netLaw M A e N))
    (funext fun q => gain_pull (coupledRows V) (select M (e.val ∘ sources g)) q)

end
end Sockets

