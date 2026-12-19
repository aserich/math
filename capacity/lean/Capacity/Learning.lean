module

public import Capacity.Prefix

/-! Reliability of the deterministic pilot-assisted decoder over the
original channel, with no transition probabilities supplied. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace MAC.Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    {Y : Type} [Fintype Y] [Nonempty Y]
    (A : Family X) (R : ι → ℝ) (s : ℕ) (C : A.Book R s) (w : Table X Y)

theorem learned_error :
    error (Ch.table w) (A.write R s Y C) (A.learn R s Y C) =
      (Training.law (A.trueLaw R w) (A.pilots R s Y)).E fun u ↦
        C.block (A.U.joint R (Ch.table w)) (C.train (A.rounds s) s u) := by
  let μ := FD.pi fun v : A.TrainingTime R s Y ↦ w (fun i ↦ A.pilot R s Y i v)
  let f := fun (b : A.Msg R s) (u : A.TrainingTime R s Y → Y) (v : A.Data s Y) ↦
    flag (C.train (A.rounds s) s (A.record R s Y u) (A.data R s Y C v) ≠ b)
  let ν := physical (Ch.table w) (A.encode R s C)
  have he (b : A.Msg R s) :
      (physical (Ch.table w) (A.write R s Y C) b).E
        (fun y ↦ flag (A.learn R s Y C y ≠ b)) =
      μ.E (fun u ↦ (ν b).E (f b u)) :=
    FD.pi_sum_E (fun j ↦ w (input (A.write R s Y C) b j)) (f b)
  refine Eq.trans (FD.agree _ he) ?_
  rw [← A.pilot_law R s w]
  refine Eq.trans (FD.swap _ μ (fun b u ↦ (ν b).E (f b u))) ?_
  refine Eq.trans ?_ (FD.map_E μ (A.record R s Y) (fun u ↦
    C.block (A.U.joint R (Ch.table w)) (C.train (A.rounds s) s u))).symm
  apply FD.agree
  intro u
  apply FD.agree
  intro b
  erw [A.channel,FD.map_E]
  rfl

def bound (Z : Type) [Fintype Z] :=
  (A.net s).trainedBound (A.bits R s) s (A.Obs R Z)

theorem learning (hC : C.Protected (A.rounds s) s)
    (hq : A.U.P.Meets (A.U.joint R (Ch.table w)) 10) :
    error (Ch.table w) (A.write R s Y C) (A.learn R s Y C) ≤ A.bound R s Y := by
  rw [A.learned_error R s C w]
  exact C.trained (A.trueLaw R w) hC hq

variable [∀ i,Fintype (X i)]

omit [Nonempty Y] [Fintype Y] in
theorem simultaneous {R : ι → ℝ} (hR : ∀ i,0 ≤ R i)
    {D : Design X} {ρ : ℝ} (hA : A.Supports R D ρ) (s : ℕ) :
    ∃ C : A.Book R s,
    (∀ W : Ch (Input X),D.Interior W R ρ →
      error W (A.encode R s C) (A.read R s C W) ≤ A.plan.error s) ∧
    ∀ (Z : Type) [Fintype Z] [Nonempty Z], ∀ w : Table X Z,D.Interior (Ch.table w) R ρ →
      error (Ch.table w) (A.write R s Z C) (A.learn R s Z C) ≤ A.bound R s Z := by
  obtain ⟨C,hC⟩ := A.plan.available s (A.room hA.1 hR s)
  refine ⟨C,?_,fun Z _ _ w hw ↦ A.learning R s C w hC (hA.2 _ hw)⟩
  intro W hW
  rw [read,A.error_eq R s C W]
  exact hC _ (fun S hn ↦ le_trans (by norm_num : (8:ℝ) ≤ 10) (hA.2 W hW S hn))

end MAC.Family
end
end Capacity

