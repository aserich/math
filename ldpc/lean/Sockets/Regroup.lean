module
public import Sockets.Preimage

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

omit [Fintype S] in
theorem Bundle.group {V W : Wire n k → Rate S} (v : ∀ i, Block (V i) a)
    (w : ∀ i, Block (W i) b) (e : Equiv.Perm (Wire n k)) (h : ∀ i, V i = W (e i)) :
    stack (fun r => stack fun i => V (r,i)) = stack (fun r => stack fun i => W (r,i)) := by
  have he := Fintype.prod_equiv e (fun x => pack (v x)) (fun x => pack (w x))
    (fun x => ext (h x))
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type] at he
  simpa only [rate_prod,rate_pack] using! congrArg rate he

def receivedTest (M : Model S Q k) (A : Sheet Q k n) (i : Fin k) (x : Wire n k) :=
  pull ((A x.1).test x.2) (M.port i)

def localRead (M : Model S Q k) (A : Sheet Q k n) (w : Fin k → Wire n k) :=
  M.localObs ⋆ₛ stack fun i => receivedTest M A i (w i)

def siteGain (M : Model S Q k) (A : Sheet Q k n) (w : Fin k → Wire n k) :=
  gain (localRead M A w) M.prior

theorem no_live (h : liveSet A = ∅) (r : Fin n) : A r ≠ .live :=
  fun hr => notMem_empty r (h ▸ mem_live.mpr hr)

theorem recv_block (M : Model S Q k) (v : Legal A b) (i : Fin k) (x : Wire n k) :
    Block (receivedTest M A i x) b := (v x.1 x.2).map _

variable [DecidableEq Y]

theorem Ready.local_block (h : Ready M tag b) (v : Legal A b) (w : Fin k → Wire n k) :
    Block (localRead M A w) (roof k b) := by
  rw [roof,pow_succ']
  exact h.loc.times (stack_block h.ge (fun _ => recv_block M v _ _))

theorem Ready.regroup (h : Ready M tag b) (v : Legal A b) (he : liveSet A = ∅)
    (e : Design n tag) :
    network M A e =
      stack (fun r => pull (localRead M A (fun i => e⁻¹.val (r,i))) (fun z => z r)) := by
  let V (x : Wire n k) := pull ((A x.1).test x.2) (wire M (e.val x))
  let W (x : Wire n k) := pull ((A (e⁻¹.val x).1).test (e⁻¹.val x).2) (wire M x)
  have hv (x) : Block (V x) b := (v _ _).map _
  have hw (x) : Block (W x) b := (v _ _).map _
  have he' (x) : V x = W (e.val x) := by simp only [V,W,deck_inv]
  have hx (r) : atRow M A e r = stack (fun i => V (r,i)) := by
    rw [atRow,row_inactive (no_live he r),testRow,pull_stack]
    rfl
  rw [network,funext hx,Bundle.group hv hw e.val he',← Bundle.merge (V := observed M)
    (fun r => h.loc.map (fun z : Config S n => z r))
    (fun r => stack_block h.ge fun i => hw (r,i))]
  simp only [localRead,pull_times,pull_stack]
  rfl

theorem Ready.base_gain (h : Ready M tag b) (v : Legal A b) (he : liveSet A = ∅)
    (e : Design n tag) :
    gain (network M A e) (iid M.prior n) =
      ∑ r : Fin n, siteGain M A (fun i => e⁻¹.val (r,i)) := by
  rw [h.regroup v he]
  exact gain_separate h.top
    (D := fun r => localRead M A (fun i => e⁻¹.val (r,i)))
    (fun r => (h.local_block v _).toChan) (fun _ => M.prior) (iid M.prior n)
    (fun r z => z r) (Dist.image_id _)

end
end Sockets

