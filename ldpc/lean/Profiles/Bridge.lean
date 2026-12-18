module
public import Profiles.Packet
public import Sockets.Variation

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

namespace Packet
variable [DecidableEq T] (B : Packet T Q b)

def ask (i : Fin B.m) (j : Fin (B.r i).degree) := B.wiring.rows.number ⟨i,j⟩

def P : Profile Q T B.d B.m B.k :=
  ⟨fun i => (B.a i).prior,fun i => (B.a i).obs.rate,
    B.wiring.vars.owner,B.wiring.rows.owner,
    fun j => (useCheck (B.r j) (B.ask j)).rate,B.t⟩

omit [DecidableEq T] in
@[simp] theorem check_at (i : Fin B.m) (j : Fin (B.r i).degree) :
    B.P.check (B.ask i j) = i := B.wiring.rows.owns ⟨i,j⟩

omit [DecidableEq T] in
theorem good (hb : 1 ≤ b) : B.P.Good b := by
  refine ⟨hb,fun i => (B.a i).ok,fun i => (B.r i).ok.map _,?_⟩
  intro i F G h
  refine (B.r i).ok.eq (f := fun u => F (fun z => u (z ∘ B.ask i)))
    (g := fun u => G (fun z => u (z ∘ B.ask i))) ?_
  intro u _
  exact h _ (fun x y he => congrArg u (funext fun j => he _ (B.check_at i j)))

def flat (n : ℕ) : Config (Config Q B.d) n ≃ (Wire n B.d → Q) :=
  ⟨Function.uncurry,Function.curry,fun _ => rfl,fun _ => rfl⟩

theorem prior (n : ℕ) :
    (iid B.P.model.prior n).image (B.flat n) =
      joint (fun x : Wire n B.d => (B.a x.2).prior) := by
  apply image_via
  intro z
  rw [joint_apply,Fintype.prod_prod_type]
  rfl

def observedGraph (e : Design n B.t) : Report (Wire n B.d → Q) :=
  (∏ x : Wire n B.d, useOwner (B.a x.2) x) *
    ∏ j : Wire n B.m, useCheck (B.r j.2) ((B.expand n).places e j)

theorem distribute_pull (L : Fin k → Rate S) (v : U → S) :
    pull (stack L) v = stack (fun i => pull (L i) v) := by
  induction k with
  | zero => rw [stack_nil,stack_nil];rfl
  | succ k ih =>
    rw [stack_next,stack_next,pull_times,ih]
    rfl

theorem table (e : Design n B.t) :
    (Report.read (B.flat n) (B.observedGraph e)).rate =
      network B.P.model (full Q B.k n) e := by
  rw [observedGraph,Fintype.prod_prod_type,Fintype.prod_prod_type,map_mul,
    Report.rate_mul,network,map_prod,map_prod,Report.product,Report.product]
  congr 2
  · apply funext
    intro x
    rw [Report.rate_read,Report.product,distribute_pull]
    change _ = pull (stack _) _
    rw [distribute_pull];rfl
  · apply funext
    intro x
    rw [Report.rate_read,Report.product,distribute_pull]
    change _ = pull (stack _) _
    rw [distribute_pull];rfl

theorem single (q : Quantity) (e : Design n B.t) :
    q.fixed (fun x : Wire n B.d => B.a x.2) (fun j : Wire n B.m => B.r j.2)
      ((B.expand n).places e) =
      q.pay (iid B.P.model.prior n) (Report.read (B.flat n) (B.observedGraph e)) := by
  rw [q.pullback,B.prior];rfl

theorem divergence (n : ℕ) : B.cost .divergence n / n = Sockets.density B.P.model B.t n := by
  simp only [cost,Plan.average,div_eq_mul_inv,Sockets.density,totalGain,B.single,Quantity.pay,B.table]
  rfl

theorem mutual_eq (hb : 1 ≤ b) (n : ℕ) : B.cost .information n / n = mutualInfo B.P.model B.t n := by
  unfold cost Plan.average mutualInfo
  congr 1
  refine (wireLaw n B.t).eq fun e => ?_
  rw [B.single,Quantity.pay,B.table]
  exact Inference.finite_info ((B.good hb).ready.net (legal_full (B.good hb).ready.ge) e) _

end Packet

end
end Profiles

