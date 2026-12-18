module
public import Extremes.Information

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))}

def influence (B : Finset (Finset (Fin k))) (a : ℝ) :=
  ∑ S ∈ B, (S.card:ℝ) * a ^ (S.card-1)

def penalty (B : Finset (Finset (Fin k))) (a : ℝ) :=
  (B.card:ℝ) - ∑ S ∈ B, a ^ S.card - (1-a) * influence B a

theorem single_replacement (j : Fin k) (S : Finset (Fin k)) (a : ℝ) :
    (∏ i ∈ S, Function.update (fun _ => a) j 1 i) =
      a ^ S.card + if j ∈ S then (1-a) * a ^ (S.card-1) else 0 := by
  by_cases e : j ∈ S
  · rw [ite_eq_left e,← mul_prod_erase _ _ e,Function.update_self,one_mul]
    have eq : ∏ i ∈ S.erase j, Function.update (fun _ => a) j 1 i =
        ∏ _i ∈ S.erase j, a :=
      prod_congr rfl fun _ hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [eq,prod_const,card_erase_of_mem e]
    have h : a ^ S.card = a ^ (S.card-1) * a :=
      (congrArg (a ^ ·) (Nat.sub_add_cancel (card_pos.mpr ⟨j,e⟩)).symm).trans (pow_succ _ _)
    rw [h]
    ring
  · rw [ite_eq_right e,add_zero,← prod_const]
    apply prod_congr rfl
    intro i hi
    have ne : i ≠ j := by rintro rfl; exact e hi
    exact Function.update_of_ne ne _ _

theorem total_replacement (B : Finset (Finset (Fin k))) (a : ℝ) :
    ∑ j : Fin k, ∑ S ∈ B, ∏ i ∈ S, Function.update (fun _ => a) j 1 i =
      (k:ℝ) * ∑ S ∈ B, a ^ S.card + (1-a) * influence B a := by
  simp only [single_replacement,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  congr 1
  rw [sum_comm]
  unfold influence
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro S hs
  rw [← sum_filter,show univ.filter (fun j => j ∈ S) = S by ext i; simp,sum_const,nsmul_eq_mul]
  ring

theorem incoming_info (d : System B) (e : BEC μ a) (θ : ℝ) :
    (∑ j : Fin k, prior.E fun c => batch (av μ) k fun u =>
       phi (slice (interactionRate θ B) u j c)) =
    bitInfo θ * ((k:ℝ) * ∑ S ∈ B, a ^ S.card + (1-a) * influence B a) := by
  rw [← total_replacement,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [replacement]
  apply mixed_info d
  intro i
  by_cases h : i = j
  · simpa only [h,Function.update_self] using fully
  · simp only [Function.update_of_ne h]
    exact e

theorem factor_loss (d : System B) (e : BEC μ a) (h : θ ∈ Set.Ico (0:ℝ) 1) :
    batch (av μ) k (dependence (interactionRate θ B)) = bitInfo θ * penalty B a := by
  have hw : 0 ≤ interactionRate θ B := fun z => (table_pos h _ z).le
  have hh := tensor_dependence (μ:=fun _ => μ) (u:=fun _ => prior) (fun _ => e.mean) hw
  simp only [tensor_same] at hh
  change _ = truth prior _ + ((k:ℝ)-1) * energy _ μ - _ at hh
  rw [hh,info_all d,bec_energy d θ e,incoming_info d e,penalty]
  ring

end
end Selection.Extremes
