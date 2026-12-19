module

public import RowLP.Integer
public import MultiView.Padding

@[expose] public section

/-! The original coordinates may have different owners and each view
may have a different dimension. Extra slots disappear from both objectives. -/

namespace RowLP.Padding
open MultiView.Many MultiView.Many.Finite MultiView.Many.Padding MultiView.Information
open RowLP.Finite Matrix Finset Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V I J : Type*} [Fintype V] [LinearOrder V] [Fintype J] [DecidableEq J]
    (o : J → V) (C : Matrix J J ℝ)

theorem erase_padding (Y : Coord V I J → ℝ) :
    linear (pairs (pad o C)) (fill o (extract o Y)) = linear (pairs (pad o C)) Y := by
  funext e
  unfold linear weight
  apply sum_congr rfl
  intro p _
  rw [raw_formula,raw_formula]
  refine sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
  by_cases h : p.val.1 = o d ∧ p.val.2 = o f
  · simp only [left,right,entry,fill,extract,h.1,h.2,ite_true]
  · simp only [entry,zero_pair o C p d f h,mul_zero,zero_mul]

theorem erase_integer (Y : Coord V I J → ℝ) (m : ℕ) :
    rawWeight (encode m (pairs (pad o C)) (fill o (extract o Y))) =
    rawWeight (encode m (pairs (pad o C)) Y) := by
  funext e
  unfold rawWeight
  exact sum_congr rfl fun p _ => int_raw_mask o C Y m e p

/-- Simultaneous exact and integer recovery for heterogeneous dimensions.
Each original coordinate has a specified view. All rows of padded noise
are discarded by the decoder before computing the objective. -/
theorem recovery {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (a : V) (owner : ∀ n, D n → V) (S : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (S n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (S n) h)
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
          let z := encode m (pairs P) Y
          ¬(Wins a σ (linear (pairs P) Y) ∧ Program.Solves a σ (rawWeight z))})
      atTop (𝓝 0) := by
  let P := fun n => pad (owner n) (S n)
  have hc : ∀ᶠ n in atTop, (P n).PosDef := by
    filter_upwards [pop, weak (1/2) (by norm_num)] with n hn hs
    exact pad_pos _ hn hs
  have hs (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Small (P n) h := by
    filter_upwards [weak h hh] with n hn
    exact pad_small _ hh.le hn
  have hi : Sufficient P ε := by
    unfold Sufficient
    filter_upwards [info] with n hn
    intro B hb ht
    rw [show P n = pad (owner n) (S n) from rfl,pad_cut]
    exact hn B hb ht
  have ht := (ordinary_lp a P hc hs he hi).add (RowLP.Finite.integer_recovery a P hc hs he hi)
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) ht
  refine le_trans ?_ (measureReal_union_le _ _)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩
  let Y := display σ (synth (Fin n) (P n) *ᵥ x.ofLp)
  let m := bound V (D n) n
  let Y' := fill (owner n) (extract (owner n) Y)
  change ¬(Wins a σ (linear (pairs (P n)) Y') ∧
    Program.Solves a σ (rawWeight (encode m (pairs (P n)) Y'))) at hbad
  unfold Y' at hbad
  rw [show P n = pad (owner n) (S n) from rfl,erase_padding,erase_integer] at hbad
  by_cases h : Wins a σ (linear (pairs (P n)) Y)
  · exact Or.inr ⟨σ,fun hw => hbad ⟨h,hw⟩⟩
  · exact Or.inl ⟨σ,h⟩

end
end RowLP.Padding
