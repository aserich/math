module
public import Erasure.Distance

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n u : ℕ} {σ : Matching n 6} {x : Words n 2} {s : Mask n 2}
    {V : Finset (Fin n × Fin 2)} {T : Finset (Fin n)}
open scoped Classical

theorem full_loss (h : (1:ℝ) ∈ Probability) (n : ℕ) (hn : 0 < n) :
    bitError bits36 checks h n = (1:ℝ)/2 := by
  let s : Mask n 2 := fun _ => true
  let x : Words n 2 := fun _ _ => true
  have he : eraseMask h n 2 = atom s := by
    refine Selection.Dist.ext fun z => ?_
    rw [eraseMask,joint_apply,atom_apply]
    by_cases hz : s = z
    · simp [← hz,s]
    rw [ite_eq_right hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    apply prod_eq_zero (mem_univ i)
    rcases hu : z i with _|_
    · simp
    exact (hi hu.symm).elim
  have hh (σ : Matching n 6) : x ∈ hidden bits36 checks σ s := by
    refine mem_hidden.mpr ⟨?_,fun _ h => by contradiction⟩
    rw [solutions,mem_filter]
    refine ⟨mem_univ _,fun _ i => ?_⟩
    change (∏ _j ∈ atCheck checks i, (-1:ℝ)) = 1
    rw [prod_const,show (atCheck checks i).card = 6 from six _]; norm_num
  have ht (σ : Matching n 6) (j : Fin n × Fin 2) : freeBit bits36 checks σ s j :=
    ⟨x,hh σ,rfl⟩
  simp only [bitError,mean,he,Selection.Dist.atom_E,freeCount,ht,ite_true,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Selection.Dist.const,Nat.cast_mul]
  field_simp

theorem bits_above {ε : ℝ} (h : ε ∈ Probability) (he : threshold < ε) :
    Tendsto (bitError bits36 checks h) atTop (𝓝 (ε * response (best ε)^3 / 2)) := by
  rcases h.2.eq_or_lt with ht|ht
  · subst ε
    have hu := largest_root h he
    have hf : best 1 = 1 := le_antisymm (best_mem _).2 (hu.2
      (show (1:ℝ) ∈ {x ∈ Probability | x = 1 * response x ^ 2} by norm_num [Probability,response]))
    rw [hf]
    norm_num [response]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (full_loss h n hn).symm
  rw [funext (bayes bits36 checks h)]
  exact ((extrinsic_positive h he ht).const_mul ε).div_const 2


end
end OnePool.Erasure
