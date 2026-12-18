module
public import UE.Controlled

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

def solutionLaw (W : Rules A M k) (X : Sample V M m k) :=
  favor (uniformLaw (V → A)) (fun z => mask (solves W X z)) (fun _ => mask_nn _)

def answers (W : Rules A M k) (X : Sample V M m k) (I : Config V l) :=
  (solutionLaw W X).image fun z => z ∘ I

def localError (W : Rules A M k) (X : Sample V M m k) (l : ℕ) :=
  (iid (uniformLaw V) l).E (fun I =>
    diff (answers W X I) (uniformLaw (Config A l))/2)

omit [DecidableEq A] [Nonempty V] in
theorem solution_sum (W : Rules A M k) (X : Sample V M m k) (F : (V → A) → ℝ) :
    found W X * (solutionLaw W X).E F = ∑ z, mask (solves W X z) * F z := by
  let U := uniformLaw (V → A)
  have he := favor_E (P := U) (f := fun z => mask (solves W X z)) (fun _ => mask_nn _) F
  rw [show U = UE.Dist.uniform (V → A) from rfl, Dist.uniform_E _] at he
  rw [Dist.uniform_E] at he
  rw [div_mul_eq_mul_div] at he
  exact (div_left_inj₀ (by positivity : (Fintype.card (V → A):ℝ) ≠ 0)).mp he

omit [DecidableEq A] [Nonempty V] in
theorem paired_sum (W : Rules A M k) (X : Sample V M m k) (F : (V → A × A) → ℝ) :
    found W X ^ 2 * (solutionLaw W X).E (fun z => (solutionLaw W X).E fun w =>
      F (couple z w)) = ∑ y, mask (solves W.pair X y) * F y := by
  rw [sq,mul_assoc,solution_sum,pair_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_left_comm,solution_sum,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

def exceptional (W : Rules A M k) (X : Sample V M m k) :=
  (solutionLaw W X).E fun z => (solutionLaw W X).E fun w =>
    mask (radius (Fintype.card V) < skew (couple z w))

omit [DecidableEq A] in
theorem exceptional_sum (W : Rules A M k) (X : Sample V M m k) :
    normalized W X ^ 2 * exceptional W X =
      sliceCount W.pair (fun y => radius (Fintype.card V) < skew y) X := by
  rw [normalized,mul_pow,mul_comm (found W X ^ 2),mul_assoc]
  have he := paired_sum W X (fun y => mask (radius (Fintype.card V) < skew y))
  unfold exceptional
  rw [he,sliceCount,surplus_pair,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
theorem exceptional_nn (W : Rules A M k) (X : Sample V M m k) : 0 ≤ exceptional W X :=
  Dist.nonneg _ fun _ => Dist.nonneg _ fun _ => mask_nn _

omit [DecidableEq A] in
theorem risk_read (h : risk W Y ≤ r) (hr : r ≤ 1/8) :
    |normalized W Y - 1| ≤ √r ∧ 0 < found W Y ∧ exceptional W Y ≤ 4*r := by
  rw [risk,← exceptional_sum] at h
  have he := exceptional_nn W Y
  have hh : (normalized W Y-1)^2 ≤ r := le_trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he)) h
  have hp : 1/2 < normalized W Y := by
    by_contra! h0
    nlinarith only [hh,h0,hr,sq_nonneg (normalized W Y-1/2)]
  have hs : (1:ℝ)/4 ≤ normalized W Y ^ 2 := by nlinarith
  refine ⟨le_sqrt_of_sq_le (by rw [sq_abs];exact hh),?_,?_⟩
  · have hn : 0 < normalized W Y := by linarith
    exact pos_of_mul_pos_left hn (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right hs he,h,sq_nonneg (normalized W Y-1)]

end
end UE

