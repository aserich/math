module
public import UE.PairTest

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

open scoped Classical

def pool (W : Rules A M k) (X : Sample V M m k) :=
  univ.filter (solves W X)

omit [DecidableEq A] [Nonempty A] [Nonempty V] in
theorem pool_size (W : Rules A M k) (X : Sample V M m k) :
    found W X = ((pool W X).card:ℝ) := by
  simp only [found,pool,mask,sum_boole]

omit [DecidableEq A] [Nonempty V] in
theorem normalized_eq (W : Rules A M k) (X : Sample V M m k) :
    normalized W X =
    (pool W X).card * (Fintype.card A:ℝ)^m / (Fintype.card A:ℝ)^Fintype.card V := by
  rw [normalized,pool_size,scale_exact,Fintype.card_fun,Nat.cast_pow,div_eq_mul_inv]
  ring

omit [Nonempty V] in
theorem fraction_answers (hz : 0 < found W Y) (I : Config V l) (v : Config A l) :
    answers W Y I v =
    ((pool W Y).filter (fun z => z ∘ I = v)).card / ((pool W Y).card:ℝ) := by
  have he := solution_sum W Y (fun z => mask (z ∘ I = v))
  simp_rw [← mask_and] at he
  rw [pool_size] at he hz
  rw [eq_div_iff hz.ne',mul_comm]
  change ((pool W Y).card:ℝ) * (solutionLaw W Y).E (fun z => mask (z ∘ I = v)) = _
  rw [he,pool,filter_filter]
  simp only [mask_def,sum_boole]

def distanceToFlat (D : Finset (V → A)) (l : ℕ) :=
  (∑ I : Fin l → V, (∑ v : Fin l → A,
    |((D.filter (fun z => z ∘ I = v)).card:ℝ) / D.card - ((Fintype.card A:ℝ)^l)⁻¹|) / 2) /
      (Fintype.card V:ℝ)^l

theorem finite_error (hz : 0 < found W Y) (l : ℕ) :
    localError W Y l = distanceToFlat (pool W Y) l := by
  rw [localError,iid_uniform,uniformLaw,Dist.uniform_E]
  simp only [diff,fraction_answers hz]
  have hu (v : Config A l) :
      uniformLaw (Config A l) v = ((Fintype.card A:ℝ)^l)⁻¹ := by
    change (Fintype.card (Fin l → A):ℝ)⁻¹ = _
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  simp only [hu,Config,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rfl

end
end UE

