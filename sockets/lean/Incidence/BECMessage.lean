module
public import OnePool.Bhattacharyya
public import OnePool.DegreeCounts
public import Erasure.Scalar
public import OnePool.Channels

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

open Stability
namespace Xor


open OnePool.Erasure
abbrev Pr := Set.Icc (0:ℝ) 1

/-- A distribution of posterior vectors, including the sign of a known bit. -/
def becLaw (u : Pr) : Belief := eraseLaw u.property

theorem bec_mean (u : Pr) : Bary fair (becLaw u) :=
  (local_block _).bary _

theorem bec_flip (u : Pr) : SymmetricLaw (becLaw u) :=
  symmetric_output (local_block _).toChan (local_sym (bec_sym u.property))

theorem bec_moment (u : Pr) (i : ℕ) : 1 - OnePool.moment (becLaw u) i = u.val :=
  erasure_loss u.property i

theorem bec_entropy (u : Pr) : av (becLaw u) entropy = log 2 * u.val := by
  refine (entropy_series _).unique ((ones.mul_right u.val).congr_fun fun i => ?_)
  rw [bec_moment]

theorem bec_pair (u v : Pr) : pairCost (becLaw u) (becLaw v) = log 2 * u.val * v.val := by
  refine (pair_series _ _).unique (((ones.mul_right u.val).mul_right v.val).congr_fun fun i => ?_)
  rw [bec_moment,bec_moment]

theorem bec_send (u : Pr) : out fair (send 1 (becLaw u)) = becLaw u :=
  moment_ext (symmetric_output (send_chan _ _) (send_symm _ _)) (bec_flip u)
    (moments_single _)

theorem bec_product {L M : Rate Bool} {a b : ℝ} {u v : Pr}
    (l : Chan L a) (k : Chan M b)
    (hl : out fair L = becLaw u) (hk : out fair M = becLaw v) :
    out fair (L ⋆ₛ M) = becLaw (u*v) := by
  refine av_ext fun f hf => ?_
  rw [l.tower k fair hf,hl,becLaw,eraseLaw,
    bec_out (g:=fun p => av (out p M) f) u.property ((av_ct hf).comp k.out_ct),
    hk,k.out_atom,k.out_atom,av_pure,av_pure,becLaw,becLaw,eraseLaw,eraseLaw,
    bec_out v.property hf,bec_out (u*v).property hf]
  change _ = u.val*v.val*_ + (1-u.val*v.val)/2 * _
  ring

theorem bec_skip : out fair skipObs = becLaw 1 := by
  refine av_ext fun f hf => ?_
  rw [skip_out,av_pure,becLaw,eraseLaw,bec_out _ hf]
  simp

theorem bec_stack {k : ℕ} {D : Fin k → Rate Bool} {a : ℝ} {v : Fin k → Pr}
    (ha : 1 ≤ a) (h : ∀ i, Chan (D i) a) (hz : ∀ i, out fair (D i) = becLaw (v i)) :
    out fair (stack D) = becLaw (∏ i, v i) := by
  induction k with
  | zero => simpa only [stack_nil,Fintype.prod_empty] using bec_skip
  | succ k ih =>
    rw [stack_next, Fin.prod_univ_succ]
    exact bec_product (h 0) (stack_chan (D:=Fin.tail D) ha fun i => h i.succ)
      (hz 0) (ih (D:=Fin.tail D) (v:=fun i => v i.succ) (fun i => h i.succ) (fun i => hz i.succ))

