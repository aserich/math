module
public import Selection.ProductVariance

/-! Unordered simple graph edges and the two coordinate systems for the
sparse block model. -/
@[expose] public section
open Selection Real Finset
noncomputable section
namespace Sparse.Edges
variable {Q : Type} {n : ℕ}

abbrev Pair (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def table (A : Q → Q → ℝ) (z : Fin 2 → Q) := A (z 0) (z 1)

def edge (A : Q → Q → ℝ) (i : Pair n) (z : Config Q n) :=
  A (z i.val.1) (z i.val.2)

theorem split_sum (f : Fin n → Fin n → ℝ) (h : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * (∑ i : Pair n, f i.val.1 i.val.2) + ∑ i, f i i := by
  let g := fun i j => if i < j then f i j else 0
  have he : (∑ i : Pair n, f i.val.1 i.val.2) = ∑ i, ∑ j, g i j := by
    let s := univ.filter (fun z : Fin n × Fin n => z.1 < z.2)
    rw [← sum_subtype (p:=fun z : Fin n × Fin n => z.1 < z.2) s (by simp [s])
      (fun z => f z.1 z.2)]
    unfold s
    rw [sum_filter,Fintype.sum_prod_type]
  have hid (i j) : f i j = g i j + g j i + (if i = j then f i j else 0) := by
    rcases lt_trichotomy i j with ht|ht|ht
    · simp [g,ht,ht.ne,ht.not_gt]
    · simp [g,ht]
    · simp [g,ht,ht.ne',ht.not_gt,h i j]
  rw [he]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [hid]
  simp only [sum_add_distrib,Fintype.sum_ite_eq]
  rw [sum_comm (f:=fun i j => g j i),two_mul]

def scaled (A : Q → Q → ℝ) (t : ℝ) (i j : Q) := 2*t*A i j

variable (Q : Type) [Fintype Q] [DecidableEq Q]
def symmetric (θ : ℝ) (i j : Q) :=
  1 + θ * ((Fintype.card Q:ℝ) * (if i = j then 1 else 0) - 1)

end Sparse.Edges
