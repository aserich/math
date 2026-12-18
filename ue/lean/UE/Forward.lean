module
public import UE.Spread

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

/-- A one-sided discrete Hamilton--Jacobi inequality. The control is the
    mean slope over h further unary samples. -/
theorem forward (P : UE.Dist V) (k m j : ℕ) (hh : 0 < h) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, volume P k (m+1) j ≤
      liftStep k h p (volume P k m j) (volume P k m (j+h)) +
      k * ((√((m:ℝ)+j)+√((m:ℝ)+j))/h) := by
  let f := volume P k m
  let p := (f (j+h)-f j)/h
  have hp : (0:ℝ) < h := by positivity
  have he : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (unary_many P k m j h).1 hp.le, (div_le_one hp).mpr (unary_many P k m j h).2⟩
  let err (x : Table V m k) (y : Config V j) :=
    (|future P h x y - f (j+h)| + |future P 0 x y - f j|) / h
  have hu (x : Table V m k) (y : Config V j) : share P x y ^ k ≤ p^k + k * err x y := by
    refine power_cost k (rate_mem _ _) he ?_ (by unfold err; positivity)
    rw [le_div_iff₀ hp]
    have heq : p*h = f (j+h)-f j := div_mul_cancel₀ _ hp.ne'
    linarith only [heq,future_gain P h x y,le_abs_self (future P h x y - f (j+h)),
      neg_le_abs (future P 0 x y - f j)]
  let X := iid (iid P k) m
  let Y := iid P j
  have herr : X.E (fun x => Y.E (err x)) ≤ (√((m:ℝ)+j)+√((m:ℝ)+j))/h := by
    have hu := future_bound P k m j h
    have hv := future_bound P k m j 0
    simp only [add_zero] at hv
    change X.E (fun x => Y.E (fun y => err x y)) ≤ _
    simp only [err,Dist.div,Dist.add]
    exact div_le_div_of_nonneg_right (add_le_add hu hv) hp.le
  refine ⟨p,he,?_⟩
  have ht := X.mono fun x => Y.mono (hu x)
  simp only [Dist.add,Dist.const,Dist.left] at ht
  change X.E (fun x => Y.E fun y => share P x y ^ k) ≤ p^k + k*X.E (fun x => Y.E (err x)) at ht
  have hz : volume P k (m+1) j - f j ≤ p^k + k*((√((m:ℝ)+j)+√((m:ℝ)+j))/h) :=
    (volume_edge P k m j).trans_le
      (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)) _))
  change _ ≤ liftStep k h p (f j) (f (j+h)) + _
  rw [liftStep,show (f (j+h)-f j)/h = p from rfl,sub_self,mul_zero,add_zero]
  linarith only [hz]

end
end UE

