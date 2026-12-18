module
public import Selection.HeldSlot

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {f : Config Q n → ℝ} {w : Links n d} {y : Config Q d}

def covPair (F : Config Q k → ℝ) (u w : Links n k) (q : Dist (Config Q n)) :=
  |q.E fun z => discrepancy F q u z * discrepancy F q w z|

def cellMass (f : Config Q n → ℝ) (w : Links n k) (q : Dist (Config Q n)) :=
  ∑ y, cellWeight f w y q

theorem covPair_ct (F : Config Q k → ℝ) (u w : Links n k) :
    Continuous (covPair F u w) :=
  (Dist.continuous_E continuous_id fun z =>
    (discrepancy_ct F u z).mul (discrepancy_ct F w z)).abs

theorem cellMass_ct (f : Config Q n → ℝ) (w : Links n k) :
    Continuous (cellMass f w) := continuous_finsetSum _ fun _ _ => cellWeight_ct _ _ _

def normTest (F : Config Q k → ℝ) (b : ℝ) (u : Links n k) (z : Config Q n) :=
  F (z ∘ u) / b

omit [Fintype Q] in
theorem normTest_small (hb : 0 < b) (hF : ∀ y, |W y| ≤ b) (u : Links n k)
    (z : Config Q n) : |normTest W b u z| ≤ 1 := by
  rw [normTest,abs_div,abs_of_pos hb,div_le_one hb]
  exact hF _

theorem covPair_decomp (hb : 0 < b) (W : Config Q k → ℝ) (u w : Links n k)
    (q : Dist (Config Q n)) :
    q.E (fun z => discrepancy W q u z * discrepancy W q w z) =
    b * q.E (fun z => normTest W b u z * discrepancy W q w z) -
    (productAt q u).E W * q.E (fun z => 1 * discrepancy W q w z) := by
  rw [← q.left,← q.left,← q.sub]
  apply q.eq
  intro z
  rw [← mul_assoc b,normTest,mul_div_cancel₀ _ hb.ne',one_mul,← sub_mul]
  rfl

theorem covPair_bound (hb : 0 < b) (hF : ∀ y, |W y| ≤ b) (u w : Links n k)
    (q : Dist (Config Q n)) :
    covPair W u w q ≤ b^2 * (cellMass (normTest W b u) w q + cellMass (fun _ => 1) w q) := by
  rw [covPair,covPair_decomp hb,mul_add,sq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hb,mul_assoc,mul_assoc b b]
  exact add_le_add (mul_le_mul_of_nonneg_left (discrepancy_bound _ _ _ hF) hb.le)
    (mul_le_mul ((productAt q u).abs_bound hF) (discrepancy_bound _ _ _ hF)
      (abs_nonneg _) hb.le)

variable [NeZero n]

theorem WeakDep.covPair_bound (h : WeakDep ρ δ) (hb : 0 < b)
    (hF : ∀ y, |W y| ≤ b) (u : Links n k) :
    (tuples n k).E (fun w => av ρ (covPair W u w)) ≤
      b^2 * (factorError Q k δ + factorError Q k δ) := by
  let f := normTest W b u
  have hw (w : Links n k) : av ρ (covPair W u w) ≤
      b^2 * (av ρ (cellMass f w) + av ρ (cellMass (fun _ => 1) w)) := by
    rw [← av_add _ (cellMass_ct _ _) (cellMass_ct _ _),← av_left]
    exact av_mono _ (covPair_ct _ _ _)
      (continuous_const.mul ((cellMass_ct _ _).add (cellMass_ct _ _)))
      (Selection.covPair_bound hb hF u w)
  refine ((tuples n k).mono hw).trans ?_
  rw [Dist.left,Dist.add]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.mixed_sum (normTest_small hb hF u) k)
    (h.mixed_sum (f := fun _ => 1) (fun _ => by simp) k)) (sq_nonneg _)

def pairError (F : Config Q k → ℝ) (q : Dist (Config Q n)) :=
  (tuples n k).E fun u => (tuples n k).E fun w => covPair F u w q

theorem pairError_nn (F : Config Q k → ℝ) (q : Dist (Config Q n)) :
    0 ≤ pairError F q :=
  Dist.nonneg _ fun _ => Dist.nonneg _ fun _ => abs_nonneg _

theorem pairError_ct (F : Config Q k → ℝ) :
    Continuous (pairError (n := n) F) :=
  Dist.continuous_E continuous_const fun _ =>
    Dist.continuous_E continuous_const fun _ => covPair_ct F _ _

theorem WeakDep.pairError (h : WeakDep ρ δ) (hb : 0 < b) (hF : ∀ y, |W y| ≤ b) :
    av ρ (Selection.pairError W) ≤ b^2 * (factorError Q k δ + factorError Q k δ) := by
  let g (u : Links n k) := fun q => (tuples n k).E fun w => covPair W u w q
  have hc (u) : Continuous (g u) := Dist.continuous_E continuous_const fun w => covPair_ct W u w
  have he (u) : av ρ (g u) = (tuples n k).E (fun w => av ρ (covPair W u w)) :=
    (av_reg ρ).average _ (w := covPair W u) (covPair_ct _ _)
  change av ρ (fun q => (tuples n k).E fun u => g u q) ≤ _
  rw [(av_reg ρ).average _ hc]
  exact ((tuples n k).mono fun u => (he u).trans_le (h.covPair_bound hb hF u)).trans_eq
    (Dist.const _ _)

end
end Selection

