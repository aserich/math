module
public import Occupy.Wiring

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

theorem factorial_split (a b : ℕ) :
    (a+b).choose a * a.factorial * b.factorial = (a+b).factorial := by
  simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)

theorem port_color {x : Fin A.n → Bool} (hx : x ∈ bits (Fin A.n) A.a)
    {v : Mask A.m (r+s)} (hv : v ∈ masks r s A.m) :
    ∀ c, pop (row d x) c = pop (col v) c := by
  have he : pop (row d x) true = d*A.a := by rw [row_pop,in_bits.mp hx]
  have hg : pop (col v) true = d*A.a := by rw [mask_pop hv,A.one]
  rintro (_|_)
  · rw [pop_false he (left_ports A),pop_false hg (right_ports A)]
  · exact he.trans hg.symm

theorem single_card {x : Fin A.n → Bool} (hx : x ∈ bits (Fin A.n) A.a)
    {v : Mask A.m (r+s)} (hv : v ∈ masks r s A.m) :
    (box (row d x) (col v)).card = (d*A.a).factorial * (d*A.b).factorial := by
  have he : pop (row d x) true = d*A.a := by rw [row_pop,in_bits.mp hx]
  rw [box_card (port_color hx hv),Fintype.prod_bool,he,pop_false he (left_ports A)]

def pairSize (a b j : ℕ) := (a-j).factorial * j.factorial * (j.factorial * (b-j).factorial)

theorem pairSize_split (ha : j ≤ a) (hb : j ≤ b) :
    (a+b).choose a * (a.choose j * b.choose j) * pairSize a b j = (a+b).factorial := by
  rw [← factorial_split a b]
  calc
    _ = (a+b).choose a * (a.choose j * j.factorial * (a-j).factorial) *
                         (b.choose j * j.factorial * (b-j).factorial) := by
      unfold pairSize
      ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial ha,Nat.choose_mul_factorial_mul_factorial hb]

theorem double_card (hx : x₁ ∈ bits (Fin A.n) A.a) (hy : x₂ ∈ shell x₁ A.a j)
    (hu : v₁ ∈ masks r s A.m) (hv : v₂ ∈ masks r s A.m)
    (hj : off (col v₁) (col v₂) = d*j) :
    (box (pair (row d x₁) (row d x₂)) (pair (col v₁) (col v₂))).card =
      pairSize (d*A.a) (d*A.b) (d*j) := by
  obtain ⟨hy,h⟩ := in_shell.mp hy
  have he := pair_pop (left_ports A)
    ((row_pop d x₁ true).trans (congrArg _ (in_bits.mp hx)))
    ((row_pop d x₂ true).trans (congrArg _ hy))
    ((row_off d x₁ x₂).trans (congrArg _ h))
  have hg := pair_pop (right_ports A) ((mask_pop hu).trans A.one.symm)
    ((mask_pop hv).trans A.one.symm) hj
  rw [box_card (fun i => (he i).trans (hg i).symm)]
  simp [Fintype.prod_prod_type,he,pairSize]
end
end Occupy
