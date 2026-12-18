module
public import Bethe.Cones

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels Address
variable (T : Tree) {c : ℝ} (hc : 0 < c)

def probability (n : ℕ) (v : T.V) (i : ℕ) := law.real (T.tailEvent hc n v i)
def survives (v : T.V) (i : ℕ) := law.real (T.forever hc v i)
def through (v : T.V) (j : ℕ) := theta c (T.w v j) * T.flip (T.survives hc) v j
def young (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  1 - ∏ j ∈ (T.ports v).erase i, (1-theta c (T.w v j)*T.flip u v j)

def escapes (v : T.V) := law.real {z | (T.bonds hc).size (v,z) = ∞}
def percolation := (T.bonds hc).μ.real {x | (T.bonds hc).size x = ∞}

theorem arm_rec (v : T.V) (i : ℕ) (E : Set Ω) (D : ℕ → Set Ω) (hm : MeasurableSet E)
    (hr : ∀ j, Reads (away (T.back v j)) (D j))
    (he : ∀ z, z ∈ E ↔ ∃ j ∈ (T.ports v).erase i, z ∈ T.arm hc v j (D j)) :
    law.real E = 1 - ∏ j ∈ (T.ports v).erase i, (1-theta c (T.w v j)*law.real (D j)) := by
  let s := (T.ports v).erase i
  have hh : Eᶜ = ⋂ j ∈ s, (T.arm hc v j (D j))ᶜ := by
    ext z; simp only [Set.mem_compl_iff,he,Set.mem_iInter,not_exists,not_and,s]
  have hp := Reads.prod labelLaw (s:=s)
    (fun j _ => (T.arm_reads hc v j (hr j)).compl) (fun _ _ _ _ h => cone_disjoint h)
  rw [← hh,measureReal_compl hm,probReal_univ] at hp
  have hq (j : ℕ) : law.real (T.arm hc v j (D j))ᶜ =
      1-theta c (T.w v j)*law.real (D j) := by
    rw [measureReal_compl (T.arm_reads hc v j (hr j)).meas,
      probReal_univ,T.arm_prob hc v j (hr j)]
  simp only [hq] at hp
  rw [← hp,sub_sub_cancel]

theorem prob_step (n : ℕ) (v : T.V) (i : ℕ) :
    T.probability hc (n+1) v i = T.young (c:=c) (T.probability hc n) v i :=
  T.arm_rec hc v i _ _ (T.tail_reads hc _ v i).meas
    (fun j => T.tail_reads hc n (T.move v j) (T.back v j)) (T.tail_step hc n v i)

theorem survives_step (v : T.V) (i : ℕ) :
    T.survives hc v i = 1 - ∏ j ∈ (T.ports v).erase i, (1-T.through hc v j) :=
  T.arm_rec hc v i _ _ (T.forever_reads hc v i).meas
    (fun j => T.forever_reads hc (T.move v j) (T.back v j)) (T.forever_step hc v i)

theorem prob_zero (v : T.V) (i : ℕ) : T.probability hc 0 v i = 1 := probReal_univ

theorem prob_limit (v : T.V) (i : ℕ) :
    Tendsto (fun n => T.probability hc n v i) atTop (𝓝 (T.survives hc v i)) := by
  let D n := T.tailEvent hc n v i
  have hD : Antitone D := antitone_nat_of_succ_le fun n _ h => (T.bonds hc).reach_le h
  have he : T.forever hc v i = ⋂ n, D n := Set.ext fun z =>
    ((T.bonds hc).all_reach (v,z) i).symm.trans (Set.mem_iInter (s:=D) (x:=z)).symm
  have ht := tendsto_measure_iInter_atTop (μ:=law) (s:=D)
    (fun n => (T.tail_reads hc n v i).meas.nullMeasurableSet) hD ⟨0,measure_ne_top law _⟩
  rw [survives,he]
  exact (ENNReal.tendsto_toReal (measure_ne_top law _)).comp ht

theorem through_prob (v : T.V) (j : ℕ) :
    law.real (T.arm hc v j (T.flip (T.forever hc) v j)) = T.through hc v j :=
  T.arm_prob hc v j (T.forever_reads hc _ _)

theorem through_unit (v : T.V) (j : ℕ) : UnitProb (T.through hc v j) := by
  rw [← T.through_prob hc v j]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem through_le (v : T.V) (i : ℕ) {j : ℕ} (hj : j ∈ T.ports v) (hne : j ≠ i) :
    T.through hc v j ≤ T.survives hc v i := by
  rw [← T.through_prob hc v j]
  exact measureReal_mono (fun z hz => (T.forever_step hc v i z).mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,hz⟩)

theorem escapes_eq (v : T.V) : T.escapes hc v = T.survives hc v (T.spare v) := by
  apply congrArg law.real
  exact Set.ext fun z => (congrArg (· = ∞) ((T.bonds hc).no_port
    (v:=(v,z)) (i:=T.spare v) fun h => T.spare_out v ((T.percolate hc).mem.mp h).1).symm).to_iff

theorem survives_le (v : T.V) (i : ℕ) : T.survives hc v i ≤ T.escapes hc v := by
  rw [T.escapes_eq hc v]
  refine measureReal_mono (fun z h => ?_)
  obtain ⟨j,hj,hz⟩ := (T.forever_step hc v i z).mp h
  refine (T.forever_step hc _ _ _).mpr ⟨j,?_,hz⟩
  rw [erase_eq_of_notMem (T.spare_out v)]
  exact (mem_erase.mp hj).2

end
end Bethe.Tree
