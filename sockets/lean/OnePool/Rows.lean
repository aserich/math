module
public import OnePool.Site

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] {U : Fin d → Bool → Selection.Dist A}
  {v : Fin k → Fin d} {w : Fin k → Fin m}
variable {X : Type}

def kernelTest (U : X → Selection.Dist A) : Rate X :=
  draw (Selection.Dist.uniform A) (fun y x => (Fintype.card A:ℝ) * U x y)

omit [Nonempty A] in
def rowLaw (U : Fin d → X → Selection.Dist A) (x : Fin d → X) :=
  joint fun i => U i (x i)

theorem product_uniform :
    joint (fun _ : Fin d => Selection.Dist.uniform A) = Selection.Dist.uniform (Fin d → A) := by
  apply Selection.Dist.ext
  intro x
  change (∏ _i : Fin d, (Fintype.card A:ℝ)⁻¹) = (Fintype.card (Fin d → A):ℝ)⁻¹
  simp

theorem row_test (K : Fin d → X → Selection.Dist A) :
    testRow (fun i => kernelTest (K i)) = kernelTest (rowLaw K) := by
  funext f
  let L := fun (i : Fin d) (y : A) (x : Fin d → X) => (Fintype.card A:ℝ) * K i (x i) y
  have he : testRow (fun i => kernelTest (K i)) f =
      tensor (fun _ : Fin d => (Selection.Dist.uniform A).E)
        (fun y => f fun x => ∏ i, L i (y i) x) :=
    stack_map _ L f
  rw [he,tensor_E (fun _ => _),product_uniform]
  refine (Selection.Dist.uniform _).eq fun y => congrArg f (funext fun x => ?_)
  simp [rowLaw,L,prod_mul_distrib,joint_apply]

omit [Nonempty A] in
def reports (U : Fin d → Bool → Selection.Dist A) (x : Words n d) :=
  rowLaw (fun _ => rowLaw U) x

theorem reports_law (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (n : ℕ) :
    stack (observed (n := n) (ensemble v w U).model) =
      kernelTest (reports (n := n) U) := by
  change testRow (fun _ : Fin n => testRow (fun i => kernelTest (U i))) = _
  rw [row_test U,row_test]
  rfl


end
end OnePool
