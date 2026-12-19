module

public import OddSpin.Curvature

@[expose] public section

open Matrix
namespace OddSpin.Vector
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def contract (K : ι → ι → Matrix ι ι ℝ) (U : Matrix ι ι ℝ) : ℝ :=
  ∑ j, ∑ a, ∑ b, ∑ i, U a j * K j i a b * U b i

omit [DecidableEq ι] in
theorem contract_add (K H : ι → ι → Matrix ι ι ℝ) (U : Matrix ι ι ℝ) :
    contract (fun j i => K j i + H j i) U = contract K U + contract H U := by
  simp only [contract,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

def tensor (C D : Matrix ι ι ℝ) (j i : ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => D j i * C a b

def crossed (C : Matrix ι ι ℝ) (j i : ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => C a i * C j b

omit [DecidableEq ι] in
theorem contract_tensor (C D U : Matrix ι ι ℝ) (hD : Dᵀ = D) :
    contract (tensor C D) U = trace (Uᵀ*C*U*D) := by
  simp only [contract,tensor,of_apply,Matrix.mul_assoc,Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  have : D i j = D j i := congrArg (fun M => M j i) hD
  rw [this]; ring

omit [DecidableEq ι] in
theorem contract_crossed (C U : Matrix ι ι ℝ) (hC : Cᵀ = C) :
    contract (crossed C) U = trace (U*C*U*C) := by
  simp only [contract,crossed,of_apply,Matrix.mul_assoc,Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  have : C i a = C a i := congrArg (fun M => M a i) hC
  rw [this]; ring

/-- Curvature with the positive Gaussian term, divided by the density. -/
def normalized (x : ι → ℝ) (D : Matrix ι ι ℝ) (j i : ι) : Matrix ι ι ℝ :=
  let p := prob x
  tensor (cov p) D j i + (changeCov p j * (cov p)⁻¹ * changeCov p i - second p j i)

theorem contract_normalized (x : ι → ℝ) {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (U : Matrix ι ι ℝ) :
    contract (normalized x D) U = curve (cov (prob x)) D U := by
  have he (j i : ι) : normalized x D j i =
      tensor (cov (prob x)) D j i + (tensor (cov (prob x)) (cov (prob x)) j i +
          crossed (cov (prob x)) j i) := by
    unfold normalized
    dsimp only
    rw [curvature_entry]
    rfl
  have hs : Dᵀ = D := by rw [← conjTranspose_eq_transpose_of_trivial];exact hD.isHermitian
  simp only [show normalized x D = _ from funext (fun j => funext (he j)),
    contract_add, contract_tensor _ _ _ hs, contract_tensor _ _ _ (cov_symm _),
    contract_crossed _ _ (cov_symm _),curve]
  ring

theorem nakano (x : ι → ℝ) {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (U : Matrix ι ι ℝ) : 0 ≤ contract (normalized x D) U := by
  rw [contract_normalized x hD]
  exact curve_nonneg (logit_posDef x).posSemidef hD _

theorem half_bound (x : ι → ℝ) {D A : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (hA : Aᵀ = A) (U : Matrix ι ι ℝ) :
    let C := cov (prob x)
    2 * trace (Uᵀ*C*A*C) - contract (normalized x D) U ≤ trace (A*C*A*C)/2 := by
  dsimp only
  rw [contract_normalized x hD]
  exact cov_polar (logit_posDef x).posSemidef hD hA U

end
end OddSpin.Vector

