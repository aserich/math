module
public import OnePool.Syndrome

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

abbrev Words (n d : ℕ) := Fin n → Fin d → Bool

def translate (x : Words n d) : Equiv.Perm (Words n d) :=
  Function.Involutive.toPerm (fun y i => addWord (x i) (y i)) fun y =>
    funext fun i => word_self (x i) (y i)

def satisfies (P : Profile Bool Unit d m k) (e : Design n P.tag) (x : Words n d) :=
  ∀ i, syndromeZero P.check (readRow P.model e i x)

/-- A binary matrix acts on the word by summing the bits reaching each
    check, modulo two. A repeated pair of incidences cancels. -/
def code (P : Profile Bool Unit d m k) (e : Design n P.tag) : Finset (Words n d) := by
  classical
  exact univ.filter (satisfies P e)

theorem code_iff (P : Profile Bool Unit d m k) (e : Design n P.tag) (x : Words n d) :
    satisfies P e x ↔ x ∈ code P e := by
  classical
  simp [code]

theorem code_nonempty (P : Profile Bool Unit d m k) (e : Design n P.tag) :
    (code P e).Nonempty := by
  refine ⟨fun _ _ => false,(code_iff P e _).mp ?_⟩
  intro i r
  change (∏ _j ∈ atCheck P.check r, bit false) = 1
  simp [bit]

theorem code_fibre (h : Binary P b) (e : Design n P.tag) :
    Identifies (fun z => translate z) (satisfies P e) (stack (atRow P.model (full Bool k n) e)) :=
  identifies_stack (A := fun i x => syndromeZero P.check (readRow P.model e i x))
    fun i => (identifies_batch h).comp (readRow P.model e i) (fun _ _ => rfl)

theorem local_invariant (h : Binary P b) (z : Fin d → Bool) :
    Invariant (addWord z) P.model.localObs := by
  apply testRow_invariant (D := P.obs) (fun i a => z i ^^ a)
  intro i
  cases z i with
  | false =>
    rw [show (fun a => false ^^ a) = id by funext a;cases a <;> rfl]
    exact id_invariant _
  | true =>
    rw [show (fun a => true ^^ a) = complement by funext a;cases a <;> rfl]
    exact h.exchange _

theorem word_invariant (h : Binary P b) (z : Words n d) :
    Invariant (translate z) (stack (observed P.model)) :=
  testRow_invariant (D := fun _ => P.model.localObs) (fun i => addWord (z i))
    fun i => local_invariant h (z i)

theorem flat_prior (h : Binary P b) (x y : Words n d) :
    iid P.model.prior n x = iid P.model.prior n y := by
  change (∏ j, joint P.prior (x j)) = ∏ j, joint P.prior (y j)
  simp only [joint_apply,h.uniform]
  rfl


end
end OnePool
