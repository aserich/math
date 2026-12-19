-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import StarOrder

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


def signedAvg :
    List (control L p) → (List (Message κ L p) → ℝ) → ℝ
  | [], G => G []
  | v::vs, G => signedAvg vs (fun xs => coinMean (fun e => G ((v,e)::xs)))

lemma signed_affine (vs : List (control L p)) (G H : List (Message κ L p) → ℝ) (r s : ℝ) :
    signedAvg vs (fun xs => r * G xs + s * H xs) = r * signedAvg vs G + s * signedAvg vs H := by
  induction vs generalizing G H with
  | nil => rfl
  | cons v vs ih =>
    rw [signedAvg,signedAvg,signedAvg,← ih]
    congr 1
    funext xs
    unfold coinMean
    rw [FiniteLaw.expect_add,FiniteLaw.expect_mul_left,FiniteLaw.expect_mul_left]

lemma signed_diff (vs : List (control L p)) (G H : List (Message κ L p) → ℝ) {B : ℝ}
    (h : ∀ xs, |G xs-H xs| ≤ B) :
    |signedAvg vs G - signedAvg vs H| ≤ B := by
  induction vs generalizing G H with
  | nil => exact h _
  | cons v vs ih =>
    rw [signedAvg,signedAvg]
    apply ih
    intro xs
    unfold coinMean
    rw [← FiniteLaw.expect_sub]
    exact FiniteLaw.abs_expect_le _ fun e => h _

lemma signed_perm {vs ws : List (control L p)} (h : vs.Perm ws)
    (G : List (Message κ L p) → ℝ) (hg : ∀ {xs ys}, xs.Perm ys → G xs = G ys) :
    signedAvg vs G = signedAvg ws G := by
  induction h generalizing G with
  | nil => rfl
  | cons v _ ih =>
    rw [signedAvg,signedAvg]
    apply ih
    intro xs ys h
    exact congrArg coinMean (funext fun e => hg (h.cons (v,e)))
  | swap a c vs =>
    simp only [signedAvg]
    congr 1
    funext xs
    unfold coinMean
    rw [FiniteLaw.expect_comm]
    apply FiniteLaw.expect_congr
    intro e
    apply FiniteLaw.expect_congr
    intro d
    exact hg (List.Perm.swap _ _ _)
  | trans _ _ ih ih' => exact (ih _ hg).trans (ih' _ hg)

def fairStar (F : Table κ p) (vs : List (control L p)) := signedAvg vs (star F)

lemma fair_perm (F : Table κ p) {vs ws : List (control L p)} (h : vs.Perm ws) :
    fairStar F vs = fairStar F ws :=
  signed_perm h _ (fun h => star_perm F h)

lemma fair_step (F : Table κ p) {B : ℝ} (hf : ∀ e s, |F e s| ≤ B)
    (a : control L p) (xs : List (control L p)) :
    |fairStar F (a::xs) - fairStar F xs| ≤ B := by
  unfold fairStar
  rw [signedAvg]
  apply signed_diff
  intro ys
  unfold coinMean
  rw [← (FiniteLaw.uniform : FiniteLaw κ).expect_const (star F ys),← FiniteLaw.expect_sub]
  exact FiniteLaw.abs_expect_le _ fun e => star_step F hf (a,e) ys

section
variable {α : Type}

/-- Retain each element independently with probability r. -/
def retain (r : ℝ) : List α → (List α → ℝ) → ℝ
  | [], G => G []
  | v::vs, G => retain r vs (fun xs => r * G (v::xs) + (1-r) * G xs)

end

lemma sign_retain (r : ℝ) (vs : List (control L p)) (G : List (Message κ L p) → ℝ) :
    thin r vs G = retain r vs (fun ws => signedAvg ws G) := by
  induction vs generalizing G with
  | nil => rfl
  | cons v vs ih =>
    rw [thin,ih,retain]
    congr 1
    funext xs
    rw [signed_affine,signedAvg]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

