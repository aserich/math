module

public import MultiView.QuadraticTests

@[expose] public section

/-!
The block matrices of the actual three-view Gaussian model.
An observed coordinate has index ((view, object), coordinate). The views
share a finite coordinate index. All three cross-covariance blocks may differ.
-/

namespace MultiView.Blocks
open MultiView.Three MultiView.Gaussian Matrix Finset
noncomputable section

abbrev Row (I : Type*) := Fin 3 × I
abbrev Coord (I D : Type*) := Row I × D

def src (k : Fin 3) : Fin 3 := if k = 2 then 1 else 0
def dst (k : Fin 3) : Fin 3 := if k = 0 then 1 else 2

variable {I D K : Type*}
def left (p : Item I) : Row I := (src p.1, p.2.1)
def right (p : Item I) : Row I := (dst p.1, p.2.2)

theorem oriented (k : Fin 3) : src k < dst k := by fin_cases k <;> decide

theorem ordered (p : Item I) : (left p).1 < (right p).1 := oriented p.1

theorem injective_pair {p q : Item I} (hl : left p = left q) (hr : right p = right q) :
    p = q := by
  rcases p with ⟨k,i,j⟩
  rcases q with ⟨l,u,v⟩
  fin_cases k <;> fin_cases l <;> simp [left,right,src,dst] at * <;> grind

theorem no_reverse (p q : Item I) : ¬(left p = right q ∧ right p = left q) := by
  rintro ⟨h₁,h₂⟩
  have hp := ordered p
  rw [h₁,h₂] at hp
  exact lt_asymm hp (ordered q)

variable [DecidableEq I]

/-- A single directed rectangular block of the full score matrix. -/
def rect (p : Item I) (B : Matrix D D ℝ) : Matrix (Coord I D) (Coord I D) ℝ :=
  Matrix.of fun x y => if x.1 = left p ∧ y.1 = right p then B x.2 y.2 else 0

def atom (R : Fin 3 → Matrix D D ℝ) (p : Item I) :=
  (1/2 : ℝ) • (rect p (R p.1) + (rect p (R p.1))ᵀ)

theorem atom_sym (R : Fin 3 → Matrix D D ℝ) (p : Item I) :
    (atom R p)ᵀ = atom R p := by
  simp only [atom, transpose_smul, transpose_add, transpose_transpose, add_comm]

variable [Fintype I] [Fintype D]

omit [DecidableEq I] in
theorem coord_sum (f : Coord I D → ℝ) :
    ∑ x, f x = ∑ i : Row I, ∑ d : D, f (i,d) := Fintype.sum_prod_type f

theorem rect_trace (p : Item I) (B : Matrix D D ℝ)
    (Q : Matrix (Coord I D) (Coord I D) ℝ) :
    (rect p B * Q).trace = ∑ d, ∑ e, B d e * Q (right p,e) (left p,d) := by
  simp only [trace, diag_apply, Matrix.mul_apply, coord_sum, rect, of_apply]
  rw [sum_eq_single_of_mem (left p) (mem_univ _)]
  · apply sum_congr rfl
    intro d _
    rw [sum_eq_single_of_mem (right p) (mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  · intro i _ hi
    simp [hi]

theorem atom_trace (p : Item I) (R : Fin 3 → Matrix D D ℝ)
    {Q : Matrix (Coord I D) (Coord I D) ℝ} (hq : Qᵀ = Q) :
    (atom R p * Q).trace = ∑ d, ∑ e, R p.1 d e * Q (left p,d) (right p,e) := by
  have tr (C : Matrix (Coord I D) (Coord I D) ℝ) :
      (Cᵀ*Q).trace = (C*Q).trace := by
    rw [← trace_transpose (Cᵀ*Q), transpose_mul, hq, transpose_transpose,
      trace_mul_comm]
  rw [atom, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, tr, rect_trace]
  simp only [smul_eq_mul]
  rw [show ∑ d, ∑ e, R p.1 d e * Q (right p,e) (left p,d) =
      ∑ d, ∑ e, R p.1 d e * Q (left p,d) (right p,e) from by
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e _
        rw [show Q (right p,e) (left p,d) = Q (left p,d) (right p,e)
          from congrArg (fun C : Matrix (Coord I D) (Coord I D) ℝ =>
            C (left p,d) (right p,e)) hq]]
  ring

theorem atom_gram (R : Fin 3 → Matrix D D ℝ) (p q : Item I) :
    (atom R p * atom R q).trace = if p = q then frob (R p.1)/2 else 0 := by
  rw [atom_trace _ _ (atom_sym R q)]
  have bad : ¬(right p = left q ∧ left p = right q) := by
    intro he
    exact no_reverse p q he.symm
  by_cases h : p = q
  · subst q
    simp only [atom, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
      rect, of_apply, bad, ite_false, ite_true, true_and, add_zero, smul_eq_mul, frob, dotProduct]
    rw [sum_comm, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  · have diff : ¬(left p = left q ∧ right p = right q) :=
      fun he => h (injective_pair he.1 he.2)
    simp only [atom, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
      rect, of_apply, bad, diff, h, ite_false, add_zero, smul_zero, mul_zero, sum_const_zero]


omit [DecidableEq I] in
theorem rankOne_trace (Y : Coord I D → ℝ) (C : Matrix (Coord I D) (Coord I D) ℝ) :
    (C * Matrix.of (fun i j => Y i * Y j)).trace = Y ⬝ᵥ (C *ᵥ Y) := by
  rw [dotProduct_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, of_apply, mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

def row (Y : Coord I D → ℝ) (i : Row I) : D → ℝ := fun d => Y (i,d)

def pairValue (R : Fin 3 → Matrix D D ℝ) (Y : Coord I D → ℝ) (p : Item I) :=
  row Y (left p) ⬝ᵥ (R p.1 *ᵥ row Y (right p))

theorem eval_atom (R : Fin 3 → Matrix D D ℝ) (Y : Coord I D → ℝ) (p : Item I) :
    Y ⬝ᵥ (atom R p *ᵥ Y) = pairValue R Y p := by
  rw [← rankOne_trace, atom_trace]
  · simp only [of_apply, pairValue, row, mulVec, dotProduct, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  · ext i j
    exact mul_comm _ _

def scores (R : Fin 3 → Matrix D D ℝ) (Y : Coord I D → ℝ) : Tables I where
  ab := fun i j => pairValue R Y (0,i,j)
  ac := fun i j => pairValue R Y (1,i,j)
  bc := fun i j => pairValue R Y (2,i,j)

omit [Fintype I] [DecidableEq I] in
theorem raw_scores (R : Fin 3 → Matrix D D ℝ) (Y : Coord I D → ℝ) (p : Item I) :
    raw (scores R Y) p = pairValue R Y p := by
  rcases p with ⟨k,i,j⟩
  fin_cases k <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem energy_eq (R : Fin 3 → Matrix D D ℝ) (p : Item I) :
    energy (frob (R 0)) (frob (R 1)) (frob (R 2)) p = frob (R p.1) := by
  rcases p with ⟨k,i,j⟩
  fin_cases k <;> rfl

variable [Fintype K]

/-- The cross-block covariances. Rows from distinct objects have zero
cross-block covariance, even if they share an observed candidate tuple. -/
def Cross (G : Matrix (Coord I D) K ℝ) (R : Fin 3 → Matrix D D ℝ) : Prop :=
  ∀ (p : Item I) (d e : D), (G*Gᵀ) (left p,d) (right p,e) =
    if p.2.1 = p.2.2 then R p.1 d e else 0

def observed (G : Matrix (Coord I D) K ℝ) (R : Fin 3 → Matrix D D ℝ)
    (x : EuclideanSpace ℝ K) : Tables I := scores R (G *ᵥ x.ofLp)

theorem frame {G : Matrix (Coord I D) K ℝ} {R : Fin 3 → Matrix D D ℝ} (h : Cross G R) :
    Frame G (atom R) (observed G R) (frob (R 0)) (frob (R 1)) (frob (R 2)) := by
  refine ⟨atom_sym R, ?_, ?_, ?_⟩
  · intro p q
    rw [energy_eq, atom_gram]
  · intro p
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      atom_trace p R (show (G*Gᵀ)ᵀ = G*Gᵀ by simp)]
    simp only [h p, center, energy_eq]
    split
    · simp_all only [frob, dotProduct]
      rw [sum_comm]
    · simp_all
  · intro x p
    rw [observed, raw_scores, quad, quad_change, eval_atom]


/-- A real symmetric matrix with small quadratic form also has small
bilinear forms. This version uses only polarization. -/
theorem polar {B : Matrix K K ℝ} {h : ℝ} (sym : Bᵀ = B)
    (cl : ∀ v : K → ℝ, |v ⬝ᵥ (B *ᵥ v)| ≤ h * (v ⬝ᵥ v)) (x y : K → ℝ) :
    |x ⬝ᵥ (B *ᵥ y)| ≤ h/2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have he : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym, dotProduct_comm]
  have hp := abs_le.mp (cl (x+y))
  have hm := abs_le.mp (cl (x-y))
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, he] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def place (i : Row I) (x : D → ℝ) : Coord I D → ℝ :=
  fun a => if a.1 = i then x a.2 else 0

theorem dot_place (i : Row I) (x : D → ℝ) (y : Coord I D → ℝ) :
    place i x ⬝ᵥ y = x ⬝ᵥ row y i := by
  simp only [dotProduct, coord_sum, place, row]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hne
    simp [hne]

theorem length_place (i : Row I) (x : D → ℝ) :
    place i x ⬝ᵥ place i x = x ⬝ᵥ x := by
  rw [dot_place]
  simp [dotProduct, place, row]

omit [DecidableEq I] in
theorem length_row (i : Row I) (Y : Coord I D → ℝ) :
    row Y i ⬝ᵥ row Y i ≤ Y ⬝ᵥ Y := by
  have h : Y ⬝ᵥ Y = ∑ j, row Y j ⬝ᵥ row Y j := by simp only [dotProduct, coord_sum, row]
  rw [h]
  exact single_le_sum (f := fun j => row Y j ⬝ᵥ row Y j)
    (fun _ _ => self_nonneg _) (mem_univ i)

theorem bilinear_place (i j : Row I) (x y : D → ℝ) (B : Matrix (Coord I D) (Coord I D) ℝ) :
    place i x ⬝ᵥ (B *ᵥ place j y) = x ⬝ᵥ (Matrix.of (fun d e => B (i,d) (j,e)) *ᵥ y) := by
  rw [dot_place]
  apply congrArg (fun u => x ⬝ᵥ u)
  ext d
  change (fun t => B (i,d) t) ⬝ᵥ place j y = _
  rw [dotProduct_comm, dot_place, dotProduct_comm]
  rfl

variable [DecidableEq D]

/-- The weak-correlation bound expressed without choosing an operator norm.
For symmetric covariance this is the spectral-norm bound on covariance minus I. -/
def Close (G : Matrix (Coord I D) K ℝ) (h : ℝ) : Prop :=
  ∀ v : Coord I D → ℝ, |v ⬝ᵥ ((G*Gᵀ-1) *ᵥ v)| ≤ h * (v ⬝ᵥ v)

theorem close_upper {G : Matrix (Coord I D) K ℝ} {h : ℝ} (cl : Close G h) (hn : 0 ≤ h) :
    Upper G (1+h) := by
  have ht : Upper Gᵀ (1+h) := by
    intro v
    have b := (abs_le.mp (cl v)).2
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose] at b
    linarith
  simpa using ht.transpose (by linarith)

theorem atom_small {G : Matrix (Coord I D) K ℝ} {R : Fin 3 → Matrix D D ℝ} {h : ℝ}
    (cross : Cross G R) (cl : Close G h) (hn : 0 ≤ h) (p : Item I) (Y : Coord I D → ℝ) :
    |Y ⬝ᵥ (atom R p *ᵥ Y)| ≤ h * (Y ⬝ᵥ Y) := by
  let q : Item I := (p.1,p.2.1,p.2.1)
  let x := row Y (left p)
  let y := row Y (right p)
  have sym : (G*Gᵀ-1)ᵀ = G*Gᵀ-1 := by simp
  have b := polar sym cl (place (left q) x) (place (right q) y)
  have eq : Matrix.of (fun d e => (G*Gᵀ-1 : Matrix (Coord I D) (Coord I D) ℝ) (left q,d) (right q,e)) = R p.1 := by
    ext d e
    have hh : (left q,d) ≠ (right q,e) := fun he => by
      have hl := ordered q
      exact (ne_of_lt hl) (congrArg (fun a : Coord I D => a.1.1) he)
    rw [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply_ne hh, sub_zero, cross q]
    simp [q]
  rw [bilinear_place, eq, length_place, length_place] at b
  rw [eval_atom, pairValue]
  refine b.trans ?_
  have hs : x ⬝ᵥ x + y ⬝ᵥ y ≤ 2 * (Y ⬝ᵥ Y) := by
    rw [two_mul]
    exact add_le_add (length_row _ _) (length_row _ _)
  linarith only [mul_le_mul_of_nonneg_left hs hn]

end
end MultiView.Blocks
