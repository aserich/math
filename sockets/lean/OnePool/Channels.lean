module
public import OnePool.Kernel
public import Sockets.Kernels

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] {U : Fin d → Bool → Selection.Dist A}
  {v : Fin k → Fin d} {w : Fin k → Fin m}

/-- Arbitrary finite-output binary channels. Outputs of zero probability
    are allowed. The reference law is uniform on the output alphabet. -/
def localTest (u : Bool → Selection.Dist A) : Rate Bool :=
  draw (Selection.Dist.uniform A) (fun y x => (Fintype.card A:ℝ) * u x y)

omit [Nonempty A] in
def SymmetricChannel (u : Bool → Selection.Dist A) :=
  ∃ σ : Equiv.Perm A, ∀ x y, u (complement x) y = u x (σ y)

theorem local_block (u : Bool → Selection.Dist A) :
    Block (localTest u) (max 2 (Fintype.card A:ℝ)) := by
  refine Block.drawn _ (by norm_num) (fun _ x => ⟨mul_nonneg (by positivity)
    ((u x).nn _),?_⟩) (Sockets.Statement.Typed.normalized u)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ((u x).le _)).trans (le_max_right _ _)

theorem local_sym {u : Bool → Selection.Dist A} (h : SymmetricChannel u) :
    Invariant complement (localTest u) := by
  intro f
  obtain ⟨σ,hσ⟩ := h
  let G := fun y => f fun x => (Fintype.card A:ℝ) * u x y
  have he (y) : (fun x => (Fintype.card A:ℝ) * u x y) ∘ complement =
      fun x => (Fintype.card A:ℝ) * u x (σ y) := funext fun x => congrArg (_ * ·) (hσ x y)
  simp only [localTest,draw,he,Selection.Dist.uniform_E]
  exact congrArg (· / (Fintype.card A:ℝ)) (Equiv.sum_comp σ G)

def ensemble (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) : Profile Bool Unit d m k :=
  ⟨fun _ => fair, fun i => localTest (U i), v, w,
    fun r => hard (atCheck w r), fun _ => ()⟩

theorem admissible (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) :
    (ensemble v w U).Good (max 2 (Fintype.card A:ℝ)) := by
  refine ⟨by norm_num,fun _ => local_block _,fun _ =>
    (hard_block _).wider (le_max_left _ _),?_⟩
  exact localized w (fun _ => Selection.Dist.uniform Unit) (fun _ _ => 1)

theorem binary_channels (v : Fin k → Fin d) (w : Fin k → Fin m)
    (hs : ∀ i, SymmetricChannel (U i)) :
    Binary (ensemble v w U) (max 2 (Fintype.card A:ℝ)) :=
  ⟨admissible v w U,fun _ => rfl,fun _ => rfl,fun i => local_sym (hs i)⟩


end
end OnePool
