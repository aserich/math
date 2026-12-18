module
public import Incidence.Bias
public import Incidence.Triples

@[expose] public section
open Selection Finset Filter Topology Real Sockets OnePool
open Codes.MET
noncomputable section
namespace Codes.Density.Xor
open Stability
variable {k : ℕ}


/-- Identification of the two three-coordinate descriptions with the
six incidences of the protograph. -/
def l (i : Fin 3) : Fin 6 := i.castAdd 3
def r (i : Fin 3) : Fin 6 := Fin.natAdd 3 i
def node : Fin 6 → Fin 2 := ![0,0,0,1,1,1]
def check : Fin 6 → Fin 3 := ![0,1,2,0,1,2]
def tags (lift : Bool) (x : Fin 6) : Fin 6 := if lift then x else (node x).castAdd 4
def emptyL (_ : Fin 2) : Rate Bool := skipObs
def glue (a b : Ends) (i : Fin 6) : Belief := Fin.addCases (motive:= fun _ => Belief) a b i

@[simp] theorem gl (a b : Ends) (i) : glue a b (l i) = a i := by simp [glue,l]
@[simp] theorem gr (a b : Ends) (i) : glue a b (r i) = b i := by unfold glue r; rw [Fin.addCases_right]
@[simp] theorem nl (i) : node (l i) = 0 := by fin_cases i <;> rfl
@[simp] theorem nr (i) : node (r i) = 1 := by fin_cases i <;> rfl
@[simp] theorem cl (i) : check (l i) = i := by fin_cases i <;> rfl
@[simp] theorem cr (i) : check (r i) = i := by fin_cases i <;> rfl
theorem apart (i) : l i ≠ r i := fun h =>
  (by simpa using congrArg node h)
theorem port_set (i) : atCheck check i = {l i,r i} := by fin_cases i <;> decide

theorem marginal (x : State k) (i : Fin k) (f : Bias → ℝ) :
    inputs x (fun p => f (p i)) = av (x i) f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [inputs,tensor]
      change av (x 0) (fun u => inputs (Fin.tail x) (fun _ => f u)) = _
      simp_rw [(inputs_mean (Fin.tail x)).const]
    | succ i =>
      rw [inputs,tensor]
      simp only [Fin.cons_succ]
      change av (x 0) (fun _ => inputs (Fin.tail x) (fun p => f (p i))) = _
      rw [av_const,ih]
      rfl

theorem single_input (x : State k) (i : Fin k) :
    (fun f => inputs x (fun p => OnePool.soft (∏ j ∈ ({i}:Finset (Fin k)), mag (p j)) f)) =
      send 1 (x i) := by
  rw [send,message_soft (mem_univ _),
    show (univ : Finset (Fin 2)).erase 0 = {1} by decide]
  funext f
  simp only [prediction,prod_singleton]
  rw [marginal x i (fun u => OnePool.soft (mag u) f),
    marginal (common 2 (x i)) 1 (fun u => OnePool.soft (mag u) f)]
  rfl

theorem from_right (a b : Ends) (i) :
    symbol check (glue a b) (l i) = send 1 (b i) := by
  unfold symbol
  rw [cl,port_set,erase_insert (by simpa using apart i),single_input,gr]

theorem from_left (a b : Ends) (i) :
    symbol check (glue a b) (r i) = send 1 (a i) := by
  unfold symbol
  rw [cr,port_set,Finset.pair_comm (l i) (r i),erase_insert (by simpa using (apart i).symm),
    single_input,gl]

theorem for_ports {P : Fin 6 → Prop} (hl : ∀ i, P (l i)) (hr : ∀ i, P (r i)) : ∀ x, P x :=
  fun x => Fin.addCases (m:=3) (n:=3) (motive:=P) hl hr x
end Codes.Density.Xor
