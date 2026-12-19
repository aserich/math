module

public import RowLP.Slots

@[expose] public section

/-! The raw ordinary LP on the coordinates actually observed. -/

namespace RowLP.Raw
open Matrix MultiView.Many MultiView.Many.Padding MultiView.Many.Finite
open MultiView.Information RowLP.Finite Finset Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
section
variable {J I : Type*} [Fintype J] [DecidableEq J] (o : J → V) {C : Matrix J J ℝ}

/-- Normalized covariance restricted to the original coordinates. -/
def compact (o : J → V) (C : Matrix J J ℝ) : Matrix J J ℝ :=
  (normalized (pad o C)).submatrix (embed o) (embed o)

theorem basis_slot (hc : C.PosDef) (i j : V × J) (hi : ¬keep o i) :
    changeBasis (pad o C) i j = (1 : Joint V J) i j := by
  rcases i with ⟨a,d⟩
  rcases j with ⟨b,f⟩
  change a ≠ o d at hi
  by_cases h : a = b
  · subst b
    simp [changeBasis,assemble,slot_row o hc hi,Matrix.one_apply]
  · simp [changeBasis,assemble,h]

theorem normalized_slot (hc : C.PosDef) (i j : V × J) (hi : ¬keep o i) :
    normalized (pad o C) i j = (1 : Joint V J) i j := by
  let P := pad o C
  have ht (f : V × J) : changeBasis P f i = (1 : Joint V J) i f := by
    rcases i with ⟨a,d⟩
    rcases f with ⟨b,k⟩
    change a ≠ o d at hi
    by_cases h : b = a
    · subst b
      simp [P,changeBasis,assemble,slot_column o hc hi,Matrix.one_apply,eq_comm]
    · simp [P,changeBasis,assemble,h,Ne.symm h]
  have hrow (k : V × J) :
      (changeBasis P * P) i k = (1 : Joint V J) i k := by
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
    · rw [basis_slot o hc _ _ hi]
      simp [P,pad,hi]
    · intro t _ hne
      rw [basis_slot o hc _ _ hi,one_apply_ne (Ne.symm hne),zero_mul]
  change (changeBasis P * P * (changeBasis P)ᵀ) i j = _
  rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [hrow,transpose_apply,ht,one_apply_eq,one_mul]
  · intro t _ hne
    rw [hrow,one_apply_ne (Ne.symm hne),zero_mul]

theorem compact_identity (hc : C.PosDef) :
    normalized (pad o C) = pad o (compact o C) := by
  ext i j
  change normalized (pad o C) i j = if keep o i ∧ keep o j then compact o C i.2 j.2
    else (1 : Joint V J) i j
  split
  · next h =>
    have h1 : embed o i.2 = i := Prod.ext h.1.symm rfl
    have h2 : embed o j.2 = j := Prod.ext h.2.symm rfl
    simp only [compact, submatrix_apply, h1,h2]
  · next h =>
    by_cases hi : keep o i
    · have hj : ¬keep o j := fun hj => h ⟨hi,hj⟩
      have hsym := (normalized_pos (pad_positive o hc)).isHermitian.apply i j
      simp only [star_trivial] at hsym
      rw [← hsym,normalized_slot o hc _ _ hj]
      simp [Matrix.one_apply,eq_comm]
    · exact normalized_slot o hc i j hi

theorem same_display (hc : C.PosDef) (Y : Coord V I J → ℝ) :
    linear (coefficients (pad o C)) (fill o (extract o Y)) =
      linear (coefficients (pad o C)) Y := by
  rw [← same_objective (pad_positive o hc),← same_objective (pad_positive o hc) Y,
    mask_standardize o hc,compact_identity o hc,RowLP.Padding.erase_padding]

theorem same_integer (hc : C.PosDef) (Y : Coord V I J → ℝ) (m : ℕ) :
    rawWeight (encode m (pairs (normalized (pad o C)))
        (standardize (pad o C) (fill o (extract o Y)))) =
      rawWeight (encode m (pairs (normalized (pad o C))) (standardize (pad o C) Y)) := by
  rw [mask_standardize o hc,compact_identity o hc,RowLP.Padding.erase_integer]

end

/-- Raw sample, raw information cuts, known arbitrary positive definite
marginal covariances. Both optimizers see only the shuffled observations. -/
theorem recovery {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (a : V) (owner : ∀ n, D n → V) (S : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (S n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (compact (owner n) (S n)) h)
    {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*Real.log n ≤ logCut (S n) (fun j => owner n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let P := pad (owner n) (S n)
          let Z := extract (owner n) (synth (Fin n) P *ᵥ x.ofLp)
          let Y := fill (owner n) (shuffle (owner n) σ Z)
          let m := bound V (D n) n
          let z := encode m (pairs (normalized P)) (standardize P Y)
          ¬(Wins a σ (linear (coefficients P) Y) ∧ Program.Solves a σ (rawWeight z))})
      atTop (𝓝 0) := by
  let P := fun n => pad (owner n) (S n)
  have hp : ∀ᶠ n in atTop, (P n).PosDef := pop.mono fun _ h => pad_positive _ h
  have hw (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Small (normalized (P n)) h := by
    filter_upwards [pop,weak h hh] with n hn hs
    rw [show P n = pad (owner n) (S n) from rfl,compact_identity _ hn]
    exact pad_small _ hh.le hs
  have hi : Sufficient P ε := by
    filter_upwards [info] with n hn
    intro B hb hb'
    rw [show P n = pad (owner n) (S n) from rfl,pad_cut]
    exact hn B hb hb'
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (exact_and_integer a P hp hw he hi)
  filter_upwards [pop] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩
  let Y := display σ (synth (Fin n) (P n) *ᵥ x.ofLp)
  let m := bound V (D n) n
  let Y' := fill (owner n) (extract (owner n) Y)
  change ¬(Wins a σ (linear (coefficients (P n)) Y') ∧ Program.Solves a σ
    (rawWeight (encode m (pairs (normalized (P n))) (standardize (P n) Y')))) at hbad
  unfold Y' at hbad
  rw [show P n = pad (owner n) (S n) from rfl,same_display _ hn,same_integer _ hn] at hbad
  exact ⟨σ,hbad⟩

end
end RowLP.Raw
