module
public import Erasure.UniformCode

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

def additional (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (j : Fin n × Fin d) :=
  if freeBit v w σ (Function.update s j true) j then (1:ℝ) else 0

theorem hidden_mono (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) {s r : Mask n d} (h : s ≤ r) :
    hidden v w σ s ⊆ hidden v w σ r := by
  intro x hx
  obtain ⟨hl,hu⟩ := mem_hidden.mp hx
  exact mem_hidden.mpr ⟨hl,fun i hi => hu i (le_antisymm ((h i).trans_eq hi) (Bool.false_le _))⟩

theorem free_mono {r : Mask n d} (h : s ≤ r)
    (ha : freeBit v w σ s j) : freeBit v w σ r j := by
  obtain ⟨x,hh,ht⟩ := ha
  exact ⟨x,hidden_mono _ _ _ h hh,ht⟩

theorem additional_mono (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (j : Fin n × Fin d) : Monotone fun s => additional v w σ s j := by
  intro s r h
  have hm : Function.update s j true ≤ Function.update r j true := by
    intro i
    by_cases hi : i = j
    · simp [hi]
    simpa [hi] using h i
  simp only [additional]
  split_ifs with ha hb <;> norm_num
  exact hb (free_mono hm ha)

theorem keep (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (j : Fin n × Fin d) :
    ((hidden v w σ (Function.update s j true)).filter fun x => x j.1 j.2 = false) =
    hidden v w σ (Function.update s j false) := by
  ext x
  rw [mem_filter,mem_hidden,mem_hidden]
  constructor
  · rintro ⟨⟨hx,hh⟩,hj⟩
    refine ⟨hx,fun i hi => ?_⟩
    by_cases ht : i = j
    · rwa [ht]
    exact hh i (by simpa [ht] using hi)
  rintro ⟨hx,hh⟩
  refine ⟨⟨hx,fun i hi => hh i ?_⟩,hh j (by simp)⟩
  by_cases ht : i = j
  · simp [ht]
  simpa [ht] using hi

theorem split_card (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (j : Fin n × Fin d) :
    #((hidden v w σ s).filter fun x => x j.1 j.2 = true) +
    #((hidden v w σ s).filter fun x => x j.1 j.2 = false) = #(hidden v w σ s) := by
  simpa using card_filter_add_card_filter_not (s := hidden v w σ s)
    (fun x => x j.1 j.2 = true)

theorem increment (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (j : Fin n × Fin d) :
    nullity v w σ (Function.update s j true) - nullity v w σ (Function.update s j false)
      = additional v w σ s j := by
  let r := Function.update s j true
  have hc := split_card v w σ r j
  have he := keep v w σ s j
  have hp := positive_card v w σ (Function.update s j false)
  rw [nullity,nullity,additional]
  split
  · next h =>
    rw [equal_halves h,he,← two_mul] at hc
    rw [← hc,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hp.ne',add_div,
      div_self (log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  next h =>
    have hz : ((hidden v w σ r).filter fun x => x j.1 j.2 = true) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x hx =>
        h ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    rw [hz,card_empty,zero_add,he] at hc
    rw [← hc,sub_self]


end
end OnePool.Erasure
