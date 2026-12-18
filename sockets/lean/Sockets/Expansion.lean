module
public import Sockets.StarRead

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] {M : Model S Q k} {z : Config S (n+1)}

namespace Canonical

def newRow (M : Model S Q k) (Bf : Buffers I k) (e : Design n tag) (ρ : Pattern k)
    (r : Fin (k+1)) :=
  pull (pull M.factor (useRow M ρ r)) (insertMap M (e.val ∘ Bf.slots))

theorem head_eq (h : Canonical Bf ρ v) (M : Model S Q k) (e : Design n tag) :
    atRow M (cold Q k (grown I)) (expand v e) 0 = newRow M Bf e ρ 0 := by
  rw [atRow,cold,ite_eq_left (grown_zero I),h.read_head]
  rfl

theorem body_eq (h : Canonical Bf ρ v) (M : Model S Q k) (e : Design n tag)
    (i : Fin k) :
    atRow M (cold Q k (grown I)) (expand v e) (Bf.g i).succ =
      pull (atRow M (cold Q k Bf.base) e (Bf.g i)) old ⋆ₛ newRow M Bf e ρ i.succ := by
  rw [atRow_empty M e (A := cold Q k Bf.base) (r := Bf.g i) (by rw [free_cold,mem_compl];exact Bf.g_off i),pull_blank,skip_together,
    atRow,cold,ite_eq_left ((grown_succ _ _).mpr (Bf.active i)),h.read_body]
  rfl

variable [DecidableEq Y]

theorem rows_eq (h : Canonical Bf ρ v) (l : Ready M tag b) (e : Design n tag) :
    stack (atRow M (cold Q k (grown I)) (expand v e)) =
      newRow M Bf e ρ 0 ⋆ₛ pull (stack (atRow M (cold Q k Bf.base) e)) old ⋆ₛ
        stack (Fin.tail (newRow M Bf e ρ)) := by
  rw [stack_next,h.head_eq,pull_stack]
  apply congrArg (newRow M Bf e ρ 0 ⋆ₛ ·)
  refine Bundle.place
    (V := fun i => pull (atRow M (cold Q k Bf.base) e i) old)
    (W := Fin.tail (atRow M (cold Q k (grown I)) (expand v e)))
    (A := Fin.tail (newRow M Bf e ρ))
    (fun r => (l.row (legal_cold Bf.base l.ge) e r).map old)
    (fun r => l.row (legal_cold (grown I) l.ge) (expand v e) r.succ)
    (fun r => (l.fac.map (useRow M ρ r.succ)).map (insertMap M (e.val ∘ Bf.slots))) Bf.inj ?_ ?_
  · exact h.body_eq M e
  exact h.elsewhere M e

omit [Fintype S] [DecidableEq Y] in
theorem splice {A B C D E : Rate S} {c d : ℝ} (ha : Block A a) (hb : Block B b)
    (hc : Block C c) (hd : Block D d) :
    (A ⋆ₛ B) ⋆ₛ C ⋆ₛ D ⋆ₛ E = (B ⋆ₛ D) ⋆ₛ A ⋆ₛ C ⋆ₛ E := by
  rw [ha.exchange hb,together_assoc,together_assoc,hc.slide hd,ha.slide hd]

theorem graph (h : Canonical Bf ρ v) (l : Ready M tag b) (e : Design n tag) :
    network M (cold Q k (grown I)) (expand v e) =
      pull (network M (cold Q k Bf.base) e) old ⋆ₛ
      pull (starObs M ρ) (insertMap M (e.val ∘ Bf.slots)) := by
  rw [network,h.rows_eq l,stack_next,network,pull_times,starObs,pull_times,
    pull_stack (fun i => pull M.factor (useRow M ρ i)),
    stack_next (fun i => pull (pull M.factor (useRow M ρ i)) (insertMap M (e.val ∘ Bf.slots)))]
  have hb : Block (stack (Fin.tail (observed (n := n+1) M))) (roof k b ^ n) :=
    stack_block l.top (fun i => l.site i.succ)
  have he : pull (stack (observed (n := n) M)) old = stack (Fin.tail (observed (n := n+1) M)) :=
    pull_stack _ _
  rw [he]
  exact splice (E := stack (Fin.tail (newRow M Bf e ρ))) (l.site 0) hb
    ((l.fac.map (useRow M ρ 0)).map (insertMap M (e.val ∘ Bf.slots)))
    ((stack_block l.top (l.row (legal_cold Bf.base l.ge) e)).map old)

end Canonical

end
end Sockets

