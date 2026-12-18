module
public import Bethe.Survival

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels Address
variable (T : Tree) {c : ℝ} (hc : 0 < c)

def viable (v : T.V) := (T.ports v).filter (fun j => 0 < T.through hc v j)

theorem no_survival_iff : T.percolation hc = 0 ↔ ∀ᵐ v ∂T.μ, T.escapes hc v = 0 := by
  let E : Set (T.V × Ω) := {x | (T.bonds hc).size x = ∞}
  have hm : MeasurableSet E := measurableSet_eq_fun (T.bonds hc).msize measurable_const
  change (T.μ.prod law).real E = 0 ↔ ∀ᵐ v ∂T.μ, law.real (Prod.mk v ⁻¹' E) = 0
  rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
  refine (Measure.ae_prod_iff_ae_ae (p:=fun x => x ∉ E) hm.compl).trans ?_
  apply eventually_congr
  exact Eventually.of_forall fun v => by
    rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem];rfl

theorem viable_joint (v : T.V) :
    0 < law.real {z | T.viable hc v ⊆ (T.bonds hc).rays (v,z)} := by
  let D j := T.arm hc v j (T.flip (T.forever hc) v j)
  have he : {z | T.viable hc v ⊆ (T.bonds hc).rays (v,z)} =
      ⋂ j ∈ T.viable hc v, D j := by
    ext z
    simp only [Set.mem_ofPred,Set.mem_iInter,Finset.subset_iff,rays,bonds,mem_filter,Decision.mem]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [and_assoc,and_iff_right (mem_filter.mp hj).1]
    rfl
  have hd j : Reads (cone j) (D j) := T.arm_reads hc _ _ (T.forever_reads hc _ _)
  rw [he,Reads.prod labelLaw (fun j _ => hd j) (fun _ _ _ _ h => cone_disjoint h)]
  exact prod_pos fun j hj => by rw [show law.real (D j) = _ from T.through_prob hc v j]
                                exact (mem_filter.mp hj).2

theorem viable_le_two (hn : ∀ᵐ x ∂(T.bonds hc).μ, (T.bonds hc).surplus x = 0) :
    ∀ᵐ v ∂T.μ, (T.viable hc v).card ≤ 2 := by
  have hh : ∀ᵐ v ∂T.μ, ∀ᵐ z ∂law, (T.bonds hc).surplus (v,z) = 0 := Measure.ae_ae_of_ae_prod hn
  filter_upwards [hh] with v hv
  by_contra! h
  have h0 : law.real {z | T.viable hc v ⊆ (T.bonds hc).rays (v,z)} = 0 := by
    rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
    filter_upwards [hv] with z hz he
    have hg : (2:ℝ) < ((T.bonds hc).N (v,z):ℝ) := by
      exact_mod_cast h.trans_le (card_le_card he)
    exact (lt_of_lt_of_le (sub_pos.mpr hg) (le_max_left _ _)).ne hz.symm
  exact (T.viable_joint hc v).ne' h0

theorem single_child (v : T.V) (i : ℕ) (h : ((T.viable hc v).erase i).card ≤ 1)
    (hp : 0 < T.survives hc v i) :
    ∃ j ∈ (T.viable hc v).erase i, T.survives hc v i = T.through hc v j := by
  have hz (j : ℕ) (hj : j ∈ (T.ports v).erase i) (hn : j ∉ (T.viable hc v).erase i) :
      1-T.through hc v j = 1 := by
    have he : T.through hc v j = 0 := le_antisymm (le_of_not_gt fun he => hn
      (mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_filter.mpr ⟨(mem_erase.mp hj).2,he⟩⟩))
      (T.through_unit hc v j).1
    rw [he,sub_zero]
  by_cases hn : ((T.viable hc v).erase i).Nonempty
  · obtain ⟨j,hj⟩ := hn
    have hj' := mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_filter.mp (mem_erase.mp hj).2).1⟩
    refine ⟨j,hj,?_⟩
    rw [T.survives_step hc,prod_eq_single_of_mem j hj'
      (fun a ha he => hz a ha (fun e => he (card_le_one.mp h _ e _ hj))),sub_sub_cancel]
  rw [T.survives_step hc,prod_eq_one (fun j hj => hz j hj (fun e => hn ⟨j,e⟩)),sub_self] at hp
  exact (lt_irrefl _ hp).elim

variable {W : ℝ}

theorem thin_extinction (hW : T.Bounded W) (Q : T.V → ℕ → Prop)
    (hs : ∀ᵐ v ∂T.μ, ∀ i, Q v i → ((T.viable hc v).erase i).card ≤ 1)
    (hg : ∀ v i, Q v i → ∀ j ∈ (T.viable hc v).erase i, T.flip Q v j) :
    ∀ᵐ v ∂T.μ, ∀ i, Q v i → T.survives hc v i = 0 := by
  have h (n : ℕ) : ∀ᵐ v ∂T.μ, ∀ i, Q v i → T.survives hc v i ≤ theta c W ^ n := by
    induction n with
    | zero => rw [pow_zero];exact Eventually.of_forall fun _ _ _ => measureReal_le_one
    | succ n ih =>
      filter_upwards [hs,T.ae_move ih] with v hv hm i hi
      by_cases hp : 0 < T.survives hc v i
      · obtain ⟨j,hj,he⟩ := T.single_child hc v i (hv i hi) hp
        rw [he,through,pow_succ']
        exact mul_le_mul (theta_le hc (T.hw _ _) (hW.2.2 _ _))
          (hm j (mem_filter.mp (mem_erase.mp hj).2).1 _ (hg v i hi j hj))
          measureReal_nonneg (theta_unit hc hW.1).1
      exact (le_of_not_gt hp).trans (pow_nonneg (theta_unit hc hW.1).1 _)
  filter_upwards [ae_all_iff.mpr h] with v hv i hi
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (theta_unit hc hW.1).1 (theta_lt hc hW.1))
    (Eventually.of_forall fun n => hv n i hi)) measureReal_nonneg
theorem reverse_viable {v : T.V} {i j : ℕ} (hi : i ∈ T.viable hc v)
    (hj : j ∈ (T.viable hc v).erase i) : T.back v j ∈ T.viable hc (T.move v j) := by
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hj,hp⟩ := mem_filter.mp hj
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  have ht : 0 < theta c (T.w v j) :=
    pos_of_mul_pos_left hp (show 0 ≤ T.flip (T.survives hc) v j from measureReal_nonneg)
  refine mem_filter.mpr ⟨T.incidence _ _ hj,?_⟩
  rw [through,flip,T.same _ _ hj,T.reverse _ _ hj,T.twice _ _ hj]
  exact mul_pos ht (hq.trans_le (T.through_le hc v j hi hne.symm))

theorem no_surplus (hW : T.Bounded W)
    (hn : ∀ᵐ x ∂(T.bonds hc).μ, (T.bonds hc).surplus x = 0) : T.percolation hc = 0 := by
  have h₁ : ∀ᵐ v ∂T.μ, ∀ i ∈ T.viable hc v, T.survives hc v i = 0 := by
    refine T.thin_extinction hc hW (fun v i => i ∈ T.viable hc v) ?_
      (fun _ _ hi _ hj => T.reverse_viable hc hi hj)
    filter_upwards [T.viable_le_two hc hn] with v hv i hi
    rw [card_erase_of_mem hi];omega
  have h₂ : ∀ᵐ v ∂T.μ, (T.viable hc v).card ≤ 1 := by
    filter_upwards [h₁] with v hv
    refine card_le_one.mpr fun i hi j hj => by_contra fun he => ?_
    have hp := (mem_filter.mp hj).2.trans_le (T.through_le hc v i (mem_filter.mp hj).1 (Ne.symm he))
    exact hp.ne (hv i hi).symm
  have h₃ : ∀ᵐ v ∂T.μ, ∀ i, True → T.survives hc v i = 0 :=
    T.thin_extinction hc hW (fun _ _ => True)
      (h₂.mono fun _ hv i _ => (card_le_card (erase_subset i _)).trans hv)
      (fun _ _ _ _ _ => trivial)
  exact (T.no_survival_iff hc).mpr (h₃.mono fun v hv =>
    (T.escapes_eq hc v).trans (hv _ trivial))

theorem excess_pos (hW : T.Bounded W) (hf : T.FiniteMean) (hs : 0 < T.percolation hc) :
    0 < ∫ x, (T.bonds hc).surplus x ∂(T.bonds hc).μ := by
  have hn : 0 ≤ (T.bonds hc).surplus := fun _ => le_max_right _ _
  refine (integral_nonneg hn).lt_of_ne (fun he => hs.ne' (T.no_surplus hc hW ?_))
  exact (integral_eq_zero_iff_of_nonneg hn
    ((T.bonds hc).surplus_int ((T.percolate hc).finite hf))).mp he.symm

end
end Bethe.Tree
