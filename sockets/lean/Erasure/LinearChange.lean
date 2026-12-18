module
public import Erasure.Optimal

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

theorem step_size (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (s : Mask n d) (j : Fin n × Fin d) :
    nullity v w σ s - nullity v w σ (Function.update s j false) ∈ Probability := by
  by_cases h : s j = false
  · rw [← h,Function.update_eq_self,sub_self];norm_num [Probability]
  have ht := increment v w σ s j
  have hc : Function.update s j true = s := by
    rw [← Bool.eq_true_of_not_eq_false h,Function.update_eq_self]
  rw [hc] at ht
  rw [ht,additional]
  split <;> norm_num [Probability]

theorem bit_change (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (s : Mask n d) (j : Fin n × Fin d) (x : Bool) :
    |nullity v w σ s - nullity v w σ (Function.update s j x)| ≤ 1 := by
  have ha := step_size v w σ s j
  have hb := step_size v w σ (Function.update s j x) j
  rw [Function.update_idem] at hb
  exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

def bitOf (v : Fin k → Fin d) (i : Fin n × Fin k) := (i.1,v i.2)

theorem hidden_swap (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (i j : Fin n × Fin k)
    (hi : s (bitOf v i) = false) (hj : s (bitOf v j) = false) :
    hidden v w (Equiv.swap i j * σ) s = hidden v w σ s := by
  ext x
  rw [mem_hidden,mem_hidden,and_comm,@and_comm (x ∈ solutions v w σ) _]
  refine and_congr_right fun h => ?_
  have he (z : Fin n × Fin k) :
      x (Equiv.swap i j z).1 (v (Equiv.swap i j z).2) = x z.1 (v z.2) := by
    have hu : x i.1 (v i.2) = false := h _ hi
    have hv : x j.1 (v j.2) = false := h _ hj
    by_cases hz : z = i
    · simp [hz,hu,hv]
    by_cases h' : z = j
    · simp [h',hu,hv]
    rw [Equiv.swap_apply_of_ne_of_ne hz h']
  rw [solutions,solutions,mem_filter,mem_filter]
  simp only [Equiv.Perm.mul_apply,he]

theorem wiring_change (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (i j : Fin n × Fin k) :
    |nullity v w (Equiv.swap i j * σ) s - nullity v w σ s| ≤ 2 := by
  let t := Function.update s (bitOf v i) false
  let r := Function.update t (bitOf v j) false
  have he : nullity v w (Equiv.swap i j * σ) r = nullity v w σ r := by
    rw [nullity,nullity,hidden_swap]
    · by_cases h : bitOf v i = bitOf v j <;> simp [r,t,h]
    simp [r]
  have hu (σ₀ : Matching n k) : 0 ≤ nullity v w σ₀ s - nullity v w σ₀ r ∧
      nullity v w σ₀ s - nullity v w σ₀ r ≤ 2 := by
    have ha := step_size v w σ₀ s (bitOf v i)
    have hb := step_size v w σ₀ t (bitOf v j)
    change nullity v w σ₀ s - nullity v w σ₀ t ∈ Probability at ha
    change nullity v w σ₀ t - nullity v w σ₀ r ∈ Probability at hb
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  rw [abs_le]
  constructor <;> linarith [hu σ,hu (Equiv.swap i j * σ)]


end
end OnePool.Erasure
