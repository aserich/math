module
public import Erasure.Decision

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}
variable {g : Decode n d} {e : Prop}

def wrongAt (j : Fin n × Fin d) (x y : Words n d) : ℝ :=
  if x j.1 j.2 = y j.1 j.2 then 0 else 1

def mistakes (x y : Words n d) := ∑ j : Fin n × Fin d, wrongAt j x y

def miss (x y : Words n d) : ℝ := if x = y then 0 else 1

theorem bit_fair (h : freeBit v w σ s j) (x y : Words n d) :
    ∑ z ∈ hidden v w σ s, wrongAt j (translate x z) y = (hidden v w σ s).card / (2:ℝ) := by
  let A := hidden v w σ s
  have he (z : Words n d) :
      wrongAt j (translate x z) y =
      if z j.1 j.2 = true then (1-wrongAt j x y) else wrongAt j x y := by
    change (if (x j.1 j.2 ^^ z j.1 j.2) = y j.1 j.2 then (0:ℝ) else 1) = _
    cases hz : z j.1 j.2 <;> cases hx : x j.1 j.2 <;> cases hy : y j.1 j.2 <;> simp [wrongAt,hx,hy]
  have hc : ((A.filter fun z => z j.1 j.2 = false).card:ℝ) + (A.filter fun z => z j.1 j.2 = false).card =
      A.card := by
    have := split_card v w σ s j
    rw [equal_halves h] at this
    exact_mod_cast this
  simp_rw [he]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  simp only [Bool.not_eq_true,equal_halves h,← mul_add,sub_add_cancel,mul_one]
  unfold A at hc
  linarith

theorem hidden_cost (hx : x ∈ solutions v w σ) (y : Words n d) :
    Falls (y ∈ consistent v w σ (received x s))
      ((hidden v w σ s).card * (freeCount v w σ s / 2))
      (∑ z ∈ hidden v w σ s, mistakes (translate x z) y) := by
  have hh (j : Fin n × Fin d) :
      Falls (y ∈ consistent v w σ (received x s))
        ((hidden v w σ s).card * ((if freeBit v w σ s j then (1:ℝ) else 0) / 2))
        (∑ z ∈ hidden v w σ s, wrongAt j (translate x z) y) := by
    by_cases hj : freeBit v w σ s j
    · rw [ite_eq_left hj,bit_fair hj,← mul_div_assoc,mul_one]
      exact Falls.rfl _ _
    rw [ite_eq_right hj,zero_div,mul_zero]
    refine ⟨sum_nonneg fun _ _ => by unfold wrongAt;split <;> norm_num,fun h => ?_⟩
    have ha (u) (hu : u ∈ hidden v w σ s) : u j.1 j.2 = false :=
      Bool.eq_false_iff.mpr (fun he => hj ⟨u,hu,he⟩)
    have ht : (x j.1 j.2 ^^ y j.1 j.2) = false := ha _ ((in_fibre hx).mp h)
    symm
    apply sum_eq_zero
    intro z hz
    change (if (x j.1 j.2 ^^ z j.1 j.2) = y j.1 j.2 then (0:ℝ) else 1) = 0
    cases hx' : x j.1 j.2 <;> cases hy : y j.1 j.2 <;> simp [hx',hy,ha z hz] at ht ⊢
  unfold mistakes freeCount
  rw [sum_comm,sum_div,mul_sum]
  exact ⟨sum_le_sum fun i _ => (hh i).1,fun h => sum_congr rfl fun i _ => (hh i).2 h⟩


end
end OnePool.Erasure
