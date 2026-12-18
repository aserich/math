module
public import OnePool.Sweep

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

def attenuate (D : Fin k → Rate Q) (t : ℝ) :=
  (1-t) • D + t • vacant Q k

theorem sizes (I : Finset (Fin n)) :
    (I.card:ℝ) + Iᶜ.card = n := by
  exact_mod_cast (show I.card + Iᶜ.card = n by
    rw [card_compl,Fintype.card_fin,Nat.add_sub_of_le
      ((card_le_univ I).trans_eq (Fintype.card_fin _))])

theorem inactive (D : Fin k → Rate Q) (I : Finset (Fin n)) :
    liveSet (mixed D I I) = ∅ := by
  ext i
  by_cases h : i ∈ I <;> simp [mixed,cold,h]

theorem initial [Fintype Q] [NeZero n] (M : Model S Q k) (D : Fin k → Rate Q)
    (I : Finset (Fin n)) (μ : Fin k → Trial Q) :
    J M (schedule (mixed D I I)) μ = F M (attenuate D (Iᶜ.card/n)) := by
  have ht : (schedule (mixed D I I)).time = 0 := by simp [schedule,inactive]
  rw [J,ht,mul_zero,zero_mul,sub_zero]
  congr 1
  funext i f
  rw [sent,ht,zero_smul,add_zero,schedule_apply,← sum_add_sum_compl I]
  rw [sum_congr rfl (show ∀ j ∈ I, (mixed D I I j).extra i f = D i f by
    intro j h; simp [mixed,h,Row.extra,Row.test])]
  rw [sum_congr rfl (show ∀ j ∈ Iᶜ, (mixed D I I j).extra i f = vacant Q k i f by
    intro j h; simp [mixed,mem_compl.mp h,Row.extra,Row.test,cold])]
  simp only [sum_const,nsmul_eq_mul,attenuate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hi := eq_sub_of_add_eq (sizes I)
  rw [hi]
  field_simp [(cast_pos n).ne']

theorem attenuation (l : Sound M b) (hd : ∀ i, Block (D i) b) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, 0 ≤ t → t < h → F M D ≤ F M (attenuate D t) + ε := by
  have hc : Continuous fun t => F M (attenuate D t) := by
    apply l.F_ct (G := attenuate D)
    intro i A _ a f ha hf
    exact ((continuous_const.sub ha).mul ((hd i).fixed ha hf)).add
      (ha.mul ((blank (S := Q) l.ge).fixed ha hf))
  obtain ⟨h,hh,hg⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε he
  refine ⟨h,hh,fun t ht hr => ?_⟩
  have hu := hg (x := t) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg ht])
  rw [Real.dist_eq,show attenuate D 0 = D by simp [attenuate]] at hu
  linarith [(abs_lt.mp hu).1]


end
end OnePool
