module

public import OddSpin.HjAxes

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

abbrev Coupling (N : ℕ) := Fin 3 × Fin N × Fin N
variable {N : ℕ} {b : ℝ}

def common (b : ℝ) (a : Pattern N) (t : Coupling N) : ℝ :=
  let i := t.2.1
  let j := t.2.2
  (√(2/(N:ℝ))/rho b) * (if t.1 = 0 then signal (a i)*signal (a j)
                         else if t.1 = 1 then other (a i)*other (a j)
                         else √(2+cross b)*signal (a i)*other (a j))

def column (b : ℝ) (a : Pattern N) (i : Fin N) : ℝ :=
  √(2*b/((N:ℝ)*rho b)) * signal (a i)

def innerSum (x y : Fin N → ℝ) := ∑ i, x i * y i
def pairX (b : ℝ) (a c : Pattern N) :=
  innerSum (signal ∘ a) (signal ∘ c)/((N:ℝ)*rho b)
def pairY (b : ℝ) (a c : Pattern N) :=
  innerSum (other ∘ a) (other ∘ c)/((N:ℝ)*rho b)

theorem product_id (A : ℝ) (x y z t : Fin N → ℝ) :
    (∑ ij : Fin N × Fin N, A * (x ij.1 * y ij.2) * (z ij.1 * t ij.2)) =
      A * innerSum x z * innerSum y t := by
  rw [Fintype.sum_prod_type,innerSum,innerSum, Finset.mul_sum _ _ A,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem common_inner (hb : Small b) (hN : 0 < N) (a c : Pattern N) :
    dot (common b a) (common b c) = 2*N*variancePart b (pairX b a c) (pairY b a c) := by
  let A := (√(2/(N:ℝ))/rho b)^2
  let x := signal ∘ a
  let y := other ∘ a
  let z := signal ∘ c
  let t := other ∘ c
  have he (k : Coupling N) : common b a k * common b c k =
      if k.1 = 0 then A * (x k.2.1 * x k.2.2) * (z k.2.1 * z k.2.2)
      else if k.1 = 1 then A * (y k.2.1 * y k.2.2) * (t k.2.1 * t k.2.2)
      else A*(2+cross b) * (x k.2.1 * y k.2.2) * (z k.2.1 * t k.2.2) := by
    have hc : 0 ≤ 2+cross b := by unfold cross; positivity
    simp only [common,x,y,z,t,A,Function.comp_apply]
    split
    · ring
    split
    · ring
    conv_rhs => rw [←Real.sq_sqrt hc]
    ring
  unfold dot
  simp_rw [he]
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [↓reduceIte,show (1:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  rw [product_id,product_id,product_id]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hr := hb.rho_pos
  dsimp only [variancePart,pairX,pairY,x,y,z,t,A]
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

end
end OddSpin.HJ

