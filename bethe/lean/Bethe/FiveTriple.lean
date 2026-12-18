module
public import Bethe.FiveSurvives

@[expose] public section
namespace Bethe.Five
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Labels
variable {T : Tree} {v : T.V} {i j n : ℕ}


open Address

def three (T : Tree) (v : T.V) (s : Finset ℕ) :=
  {z : Ω | s ⊆ (T.bonds hc).rays (v,z)}

theorem three_meas (v : T.V) (s : Finset ℕ) : MeasurableSet (three T v s) :=
  (show MeasurableSet {u : Finset ℕ | s ⊆ u} from Set.to_countable _ |>.measurableSet).preimage
    ((T.bonds hc).mrays.comp (measurable_const.prodMk measurable_id))

theorem enough (s : Finset ℕ) (hs : s ⊆ T.ports v) :
    law.real (three T v s) = ∏ j ∈ s, T.through hc v j := by
  let D j := T.arm hc v j (T.flip (T.forever hc) v j)
  have he : three T v s = ⋂ j ∈ s, D j := by
    ext z
    simp only [three,Set.mem_ofPred,Set.mem_iInter,Finset.subset_iff,rays,bonds,mem_filter,Decision.mem]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [and_assoc,and_iff_right (hs hj)]
    rfl
  have hd j : Reads (cone j) (D j) := T.arm_reads hc _ _ (T.forever_reads hc _ _)
  rw [he,Reads.prod labelLaw (fun j _ => hd j) (fun _ _ _ _ h => cone_disjoint h)]
  exact prod_congr rfl fun j _ => T.through_prob hc v j

def bonus (T : Tree) (v : T.V) := ∫ z, (T.bonds hc).surplus (v,z) ∂law

theorem bonus_nn (T : Tree) (v : T.V) : 0 ≤ bonus T v :=
  integral_nonneg (fun _ => le_max_right _ _)

theorem surplus_integrable (T : Tree) (v : T.V) :
    Integrable (fun z => (T.bonds hc).surplus (v,z)) law := by
  refine int_bound ((T.bonds hc).msurplus.comp (measurable_const.prodMk measurable_id))
    (L:=T.degree v) (fun z => ?_)
  rw [abs_of_nonneg (le_max_right _ _)]
  exact ((T.bonds hc).surplus_bound _).trans (Nat.cast_le.mpr
    (card_le_card (show (T.bonds hc).ports (v,z) ⊆ T.ports v from
      fun _ h => ((T.percolate hc).mem.mp h).1)))

theorem bonus_ge (s : Finset ℕ) (hs : s.card = 3) : law.real (three T v s) ≤ bonus T v := by
  let f := (three T v s).indicator (fun _ => (1:ℝ))
  have hi : Integrable f law := (integrable_const _).indicator (three_meas _ _)
  have he : (∫ z, f z ∂law) = law.real (three T v s) := by
    rw [integral_indicator_const _ (three_meas _ _),smul_eq_mul,mul_one]
  rw [← he]
  apply integral_mono hi (surplus_integrable T v)
  intro z
  by_cases h : z ∈ three T v s
  · have hh : (3:ℝ) ≤ ((T.bonds hc).N (v,z):ℝ) := by
      exact_mod_cast hs.symm.trans_le (card_le_card h)
    unfold f
    rw [Set.indicator_of_mem h]
    exact le_trans (by linarith : 1 ≤ ((T.bonds hc).N (v,z):ℝ)-2) (le_max_left _ _)
  unfold f
  rw [Set.indicator_of_notMem h]
  exact le_max_right _ _

theorem bonus_bound (hw : uniform T) (hl : 6 ≤ (loops T v).card) :
    (1/6)^3 ≤ bonus T v := by
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq ((by norm_num : 3 ≤ 6).trans hl)
  refine le_trans ?_ (bonus_ge s hcard)
  rw [enough s (hs.trans (filter_subset _ _))]
  simpa only [prod_const,hcard] using prod_le_prod₀ (s:=s)
    (fun _ _ => by norm_num : ∀ i ∈ s, (0:ℝ) ≤ 1/6)
    (fun i hi => (through hw hl (hs hi)).le)

theorem total_bonus (hf : T.FiniteMean) :
    (∫ x, (T.bonds hc).surplus x ∂(T.bonds hc).μ) = ∫ v, bonus T v ∂T.μ :=
  integral_prod (fun p : T.V × Ω => (T.bonds hc).surplus p)
    ((T.bonds hc).surplus_int ((T.percolate hc).finite hf))

end
end Bethe.Five
