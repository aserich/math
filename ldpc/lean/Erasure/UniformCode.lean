module
public import Erasure.Masks

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

def prior (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :=
  lottery (feasible v w σ)

def massAt (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (h : ε ∈ Probability) (o : Data n d) (x : Words n d) :=
  prior v w σ x * memory h x o

theorem joint_code (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (h : ε ∈ Probability) (o : Data n d) (x : Words n d) :
    massAt v w σ h o x = if x ∈ consistent v w σ o then
      (↑(solutions v w σ).card:ℝ)⁻¹ * eraseMask h n d (erased o) else 0 := by
  rw [massAt,prior,lottery_at]
  by_cases h₁ : x ∈ solutions v w σ
  · rw [ite_eq_left h₁]
    by_cases h₂ : received x (erased o) = o
    · rw [ite_eq_left (mem_consistent.mpr ⟨h₁,h₂⟩),
        (congrArg (memory h x) h₂.symm).trans (report_match _ _ _)]
    rw [report_zero h x o h₂,ite_eq_right (fun k => h₂ (mem_consistent.mp k).2),mul_zero]
  rw [ite_eq_right h₁,zero_mul,ite_eq_right (fun k => h₁ (mem_consistent.mp k).1)]

theorem observation_mass (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (h : ε ∈ Probability) (o : Data n d) :
    ∑ x, massAt v w σ h o x = (consistent v w σ o).card *
      ((↑(solutions v w σ).card:ℝ)⁻¹ * eraseMask h n d (erased o)) := by
  simp only [joint_code,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]

theorem uniform_cost (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (h : ε ∈ Probability) (o : Data n d) (x : Words n d) :
    -(massAt v w σ h o x * log (massAt v w σ h o x / ∑ t, massAt v w σ h o t)) =
      massAt v w σ h o x * log (hidden v w σ (erased o)).card := by
  rw [observation_mass,joint_code]
  split
  · next hx =>
    obtain ⟨hh,ht⟩ := mem_consistent.mp hx
    rw [← ht] -- only the observation is replaced
    rw [erased_received,fibre_size hh]
    generalize (↑(solutions v w σ).card:ℝ)⁻¹ * eraseMask h n d (erased o) = z
    by_cases hz : z = 0
    · simp [hz]
    rw [mul_comm (↑(hidden v w σ (erased o)).card:ℝ) z,← div_div,
      div_self hz,one_div,log_inv,mul_neg,neg_neg]
  simp

def nullity (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (s : Mask n d) :=
  log (hidden v w σ s).card/log 2

theorem mean_nullity (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (h : ε ∈ Probability) :
    conditionalEntropy (prior v w σ) (memory h) / log 2 =
      (eraseMask h n d).E (nullity v w σ) := by
  let f := fun o => log (hidden v w σ (erased o)).card
  have he (x : Words n d) : (memory h x).E f =
      (eraseMask h n d).E (fun s => log (hidden v w σ s).card) := by
    rw [mask_expect];simp only [f,erased_received]
  have ht : conditionalEntropy (prior v w σ) (memory h) =
      (prior v w σ).E (fun x => (memory h x).E f) := by
    change (∑ o, -(∑ x, massAt v w σ h o x *
      log (massAt v w σ h o x / (∑ t, massAt v w σ h o t)))) = _
    simp only [← sum_neg_distrib,uniform_cost]
    rw [sum_comm]
    simp only [Selection.Dist.E,mul_sum,massAt,mul_assoc,f]
  rw [ht,funext he,Selection.Dist.const,← Selection.Dist.div]
  rfl


end
end OnePool.Erasure
