module
public import Incidence.Dither
public import OnePool.Channels

@[expose] public section
open Selection Sockets Finset Filter Topology MeasureTheory OnePool Real
noncomputable section
namespace Codes.MET
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ} {a b : ℝ}

variable (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y) (L : Fin d → Rate Bool)

/-- Arbitrary edge types, uniform inputs, parity observations, and local channels. -/
def graph : Profile Bool Y d m k :=
  ⟨fun _ => fair,L,v,w,fun r => hard (atCheck w r),tag⟩

def checkZero (e : Design n tag) (x : Words n d) :=
  ∀ i, syndromeZero w (readRow (graph v w tag L).model e i x)

def kernel (e : Design n tag) : Finset (Words n d) := by
  classical
  exact univ.filter (checkZero v w tag L e)

theorem kernel_mem (e : Design n tag) (x) :
    checkZero v w tag L e x ↔ x ∈ kernel v w tag L e := by
  classical
  simp [kernel]

theorem kernel_ne (e : Design n tag) : (kernel v w tag L e).Nonempty := by
  refine ⟨fun _ _ => false,(kernel_mem v w tag L e _).mp ?_⟩
  intro i r
  change (∏ _j ∈ atCheck w r, bit false) = 1
  simp [bit]

theorem fibre (e : Design n tag) :
    Identifies (fun z => translate z) (checkZero v w tag L e)
      (stack (atRow (graph v w tag L).model (full Bool k n) e)) := by
  have hc : Identifies addWord (syndromeZero w) (graph v w tag L).model.factor :=
    identifies_stack (A:=fun r x => wordSign (atCheck w r) x = 1)
      (fun r => identifies_hard (atCheck w r))
  exact identifies_stack (A:=fun i x =>
    syndromeZero w (readRow (graph v w tag L).model e i x))
      fun i => hc.comp (readRow (graph v w tag L).model e i) (fun _ _ => rfl)

theorem word_sym (hs : ∀ i, Invariant complement (L i)) (z : Words n d) :
    Invariant (translate z) (stack (observed (graph v w tag L).model)) := by
  refine testRow_invariant (D:=fun _ => (graph v w tag L).model.localObs)
    (fun i => addWord (z i)) fun i => ?_
  apply testRow_invariant (D:=L) (fun j a => z i j ^^ a)
  intro j
  cases z i j with
  | false =>
    rw [show (fun a => false ^^ a) = id by funext a;cases a <;> rfl]
    exact id_invariant _
  | true =>
    rw [show (fun a => true ^^ a) = complement by funext a;cases a <;> rfl]
    exact hs _

def transmitted (e : Design n tag) (z : Words n d) :=
  remaining (lottery (kernel_ne v w tag L e))
    (pull (stack (observed (graph v w tag L).model)) (translate z))

def dithered (n : ℕ) :=
  (wireLaw n tag).E (fun e => (iid (graph v w tag L).model.prior n).E
    (transmitted v w tag L e)) / n / d

def givenCode (e : Design n tag) :=
  remaining (lottery (kernel_ne v w tag L e))
    (stack (observed (graph v w tag L).model))

def codeEntropy (n : ℕ) :=
  (wireLaw n tag).E (givenCode v w tag L) / n / d

theorem iid_uniform (x y : Words n d) :
    iid (graph v w tag L).model.prior n x = iid (graph v w tag L).model.prior n y := by
  change (∏ j, joint (graph v w tag L).prior (x j)) = ∏ j, joint (graph v w tag L).prior (y j)
  simp only [joint_apply,graph]
  rfl

theorem dither_identity (hb : 1 ≤ b) (h : ∀ a, Chan (L a) b) :
    (graph v w tag L).posteriorEntropy = dithered v w tag L := by
  funext n
  let P := graph v w tag L
  have hc : Chan P.model.localObs (b^d) := testRow_chan hb h
  have hf : Chan P.model.factor (2^m) :=
    stack_chan (by norm_num : (1:ℝ) ≤ 2) fun r => (hard_block _).toChan
  have hl := stack_chan hc.ge fun i : Fin n => hc.lift_map (fun x : Words n d => x i)
  refine congrArg (fun x : ℝ => x / n / d) ((wireLaw n tag).eq fun e => ?_)
  have hr := stack_chan hf.ge fun i : Fin n => hf.lift_map (readRow P.model e i)
  exact dither translate _ (iid_uniform v w tag L) (kernel_ne v w tag L e)
    (kernel_mem v w tag L e) hl hr (fibre v w tag L e)

theorem zero_syndrome (hs : ∀ i, Invariant complement (L i)) :
    dithered v w tag L = codeEntropy v w tag L := by
  funext n
  let P := graph v w tag L
  refine congrArg (fun x : ℝ => x / n / d) ((wireLaw n tag).eq fun e => ?_)
  refine ((iid P.model.prior n).eq (g:=fun _ => givenCode v w tag L e)
    (fun z => ?_)).trans ((iid P.model.prior n).const _)
  have he : pull (stack (observed P.model)) (translate z) = stack (observed P.model) :=
    funext (word_sym v w tag L hs z)
  unfold transmitted givenCode
  rw [he]
end Codes.MET

