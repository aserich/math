module
public import UE.Maximizer

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

abbrev uniformLaw (V : Type) [Fintype V] [Nonempty V] := UE.Dist.uniform V

def lead (b : ℝ) (x : Table V m k) := hall b x - hall 1 x

omit [Fintype V] in
theorem grant_nn (x : Table V m k) (S : Finset V) (b : ℝ) :
    -b * S.card ≤ grant (debit V b) inside x S := by
  rw [grant_apply,debit]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => ((inside_gain _).bounds _).1)

theorem hall_nn (x : Table V m k) (b : ℝ) : 0 ≤ hall b x := by
  simpa only [card_empty,Nat.cast_zero,mul_zero,hall] using
    (grant_nn x ∅ b).trans (to_peak _ ∅)

theorem lead_bound [Nonempty V] (x : Table V m k) (y : Config V j) (b : ℝ) :
    (1-b) * Fintype.card V * share (uniformLaw V) x y - j ≤ lead b x := by
  let S := topSet (block x y)
  have he : (Fintype.card V:ℝ) * share (uniformLaw V) x y = S.card := by
    rw [share,uniformLaw,mass_unif,mul_div_cancel₀ _ (by positivity)]
  have hu : hall 1 x ≤ peak (block x y) := by
    apply peak_le
    intro T
    refine le_trans ?_ (to_peak _ T)
    rw [block,grant_apply _ token]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => ((token_gain (y i)).bounds T).1)
  have ht : hall 1 x ≤ block x y S := hu
  have hc : grant (debit V b) inside x S ≤ hall b x := to_peak _ S
  have hs : (∑ i, token (y i) S) ≤ (j:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => ((token_gain (y i)).bounds S).2)
  rw [mul_assoc,he,lead]
  simp only [block,grant_apply,debit] at ht hc
  linarith only [ht,hc,hs]

def meanLead (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k m : ℕ) (b : ℝ) :=
  (iid (iid (uniformLaw V) k) m).E (lead b)

theorem lead_slope (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k m j : ℕ) (b : ℝ) :
    (1-b)*Fintype.card V * (volume (uniformLaw V) k m (j+1) -
      volume (uniformLaw V) k m j) - j ≤ meanLead V k m b := by
  let X := iid (iid (uniformLaw V) k) m
  let Y := iid (uniformLaw V) j
  have hl := X.mono (fun x => Y.mono fun y => lead_bound x y b)
  rw [volume_unary]
  simp only [Dist.sub,Dist.left,Dist.const] at hl
  exact hl

theorem grant_cost (x : Table V m k) (b : ℝ) : hall b x ≤ (m:ℝ) + max (-b) 0*Fintype.card V := by
  apply peak_le
  intro T
  have hs : (∑ i, inside (x i) T) ≤ (m:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => ((inside_gain (x i)).bounds T).2)
  rw [grant_apply,debit,add_comm]
  exact add_le_add hs (mul_le_mul (le_max_left ..) (by exact_mod_cast card_le_univ T)
    (by positivity) (le_max_right ..))

end
end UE

