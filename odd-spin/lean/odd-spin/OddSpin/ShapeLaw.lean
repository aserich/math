module
public import OddSpin.TwoBranches

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # A determining class for laws of finite height arrays -/

inductive Basic : Set Shape → Prop
  | coord (i j : ℕ) (t : ℝ) : Basic {T | t ≤ T i j}
  | meet {S U : Set Shape} (hS : Basic S) (hU : Basic U) : Basic (S ∩ U)

lemma Basic.meas {S : Set Shape} (h : Basic S) : MeasurableSet S := by
  induction h with
  | coord i j t => exact measurableSet_le measurable_const (by fun_prop)
  | meet _ _ ih ig => exact ih.inter ig

open MeasurableSpace in
lemma basic_generate :
    (inferInstance : MeasurableSpace Shape) = generateFrom {S | Basic S} := by
  refine le_antisymm ?_ (generateFrom_le fun S h => Basic.meas h)
  rw [← comap_id (m:=(inferInstance : MeasurableSpace Shape)),← measurable_iff_comap_le]
  have h (i j : ℕ) : @Measurable Shape ℝ (generateFrom {S | Basic S}) _ (fun T => T i j) := by
    let : MeasurableSpace Shape := generateFrom {S | Basic S}
    apply measurable_of_Ici
    intro t
    exact GenerateMeasurable.basic _ (Basic.coord i j t)
  let : MeasurableSpace Shape := generateFrom {S | Basic S}
  exact Measurable.of_eval (fun i => Measurable.of_eval (h i))

def Boxed (n : ℕ) (A : Shape) := ∀ i < n, ∀ j < n, A i j ∈ Icc (0:ℝ) 1
def above (n : ℕ) (A T : Shape) := ∀ i < n, ∀ j < n, A i j ≤ T i j

variable {n : ℕ} {A T : Shape}

lemma above_meas (n : ℕ) (A : Shape) : Measurable (fun U => yes (above n A U)) := by
  apply yes_meas
  simp only [above,ofPred_forall]
  repeat' apply MeasurableSet.iInter; intro
  exact measurableSet_le measurable_const (by fun_prop)

lemma above_zero (hT : Valid n T) : above n 0 T := fun i _ j _ => hT.nn i j

lemma Basic.box {S : Set Shape} (h : Basic S) (hT : Valid n T) (hm : T ∈ S) :
    ∃ A, Boxed n A ∧ ∀ U, Valid n U → (U ∈ S ↔ above n A U) := by
  induction h with
  | coord i j t =>
    change t ≤ T i j at hm
    by_cases h : t ≤ 0
    · exact ⟨0,fun _ _ _ _ => ⟨le_rfl,zero_le_one⟩,fun U hu =>
        iff_of_true (h.trans (hu.nn i j)) (above_zero hu)⟩
    have hi : i < n := lt_of_not_ge fun h' => h (hm.trans_eq (hT.upper h' j))
    have hj : j < n :=
      lt_of_not_ge fun h' => h (hm.trans_eq ((hT.comm i j).trans (hT.upper h' i)))
    refine ⟨fun a b => if a=i ∧ b=j then t else 0,?_,?_⟩
    · intro a ha b hb
      dsimp only
      split
      · exact ⟨(lt_of_not_ge h).le,hm.trans (hT.le _ _)⟩
      · exact ⟨le_rfl,zero_le_one⟩
    intro U hu
    constructor
    · intro hh a _ b _
      dsimp only
      split
      · next h' => obtain ⟨rfl,rfl⟩ := h'; exact hh
      · exact hu.nn _ _
    · intro h'
      simpa only [mem_ofPred_eq,eq_self, and_self,ite_true] using h' i hi j hj
  | @meet S U _ _ ih ig =>
    obtain ⟨A,ha,hea⟩ := ih hm.1
    obtain ⟨B,hb,heb⟩ := ig hm.2
    refine ⟨fun i j => max (A i j) (B i j),fun i hi j hj =>
      ⟨(ha _ hi _ hj).1.trans (le_max_left _ _),max_le (ha _ hi _ hj).2 (hb _ hi _ hj).2⟩,?_⟩
    intro V hv
    rw [mem_inter_iff,hea V hv,heb V hv]
    exact ⟨fun ⟨a,b⟩ i hi j hj => max_le (a i hi j hj) (b i hi j hj),
      fun f => ⟨fun i hi j hj => (max_le_iff.mp (f i hi j hj)).1,
        fun i hi j hj => (max_le_iff.mp (f i hi j hj)).2⟩⟩

theorem shape_ext {μ ν : Measure Shape} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ T ∂μ, Valid n T) (hν : ∀ᵐ T ∂ν, Valid n T)
    (h : ∀ A, Boxed n A → (∫ T, yes (above n A T) ∂μ) = ∫ T, yes (above n A T) ∂ν) :
    μ = ν := by
  apply ext_of_generate_finite _ basic_generate
    (fun _ h₁ _ h₂ _ => Basic.meet h₁ h₂) _ (by simp)
  intro S hS
  have hh : Basic S := hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change μ.real {x | x ∈ S} = ν.real {x | x ∈ S}
  rw [← yes_integral (p:=fun T => T ∈ S) μ hh.meas,← yes_integral (p:=fun T => T ∈ S) ν hh.meas]
  by_cases he : ∃ T ∈ S, Valid n T
  · obtain ⟨T,ht,hv⟩ := he
    obtain ⟨A,ha,hb⟩ := hh.box hv ht
    refine (integral_congr_ae ?_).trans ((h A ha).trans (integral_congr_ae ?_))
    · filter_upwards [hμ] with U hu using congrArg yes (propext (hb _ hu))
    · filter_upwards [hν] with U hu using congrArg yes (propext (hb _ hu).symm)
  have hz {μ : Measure Shape} (ha : ∀ᵐ T ∂μ, Valid n T) :
      (∫ T, yes (T ∈ S) ∂μ) = 0 := by
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    filter_upwards [ha] with T ht using no_of (fun hm => he ⟨T,hm,ht⟩)
  rw [hz hμ,hz hν]

lemma above_succ {l : ℕ} (hv : Valid l T) (h : n < l)
    (hn : A n n ≤ 1) :
    above (n+1) A T ↔ above n A T ∧ hit n (fun i => max (A n i) (A i n)) T n := by
  constructor
  · intro ht
    exact ⟨fun i hi j hj => ht i (by omega) j (by omega),
      fun i hi => max_le (ht n (by omega) i (by omega))
        ((ht i (by omega) n (by omega)).trans_eq (hv.comm _ _))⟩
  rintro ⟨ht,hu⟩ i hi j hj
  rcases i.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi'
  · rcases j.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
    · exact hn.trans_eq (hv.refl h).symm
    exact (max_le_iff.mp (hu j hj')).1
  rcases j.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
  · exact (max_le_iff.mp (hu i hi')).2.trans_eq (hv.comm _ _)
  exact ht i hi' j hj'

end
end OddSpin.Tree
