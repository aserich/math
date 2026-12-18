module
public import Bethe.SeeWeight

@[expose] public section
namespace Bethe.Tree.Question
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {u v : T.Question r} {s₁ s₂ : Set (T.Question r)} {g : T.Question r → ℝ}
open scoped symmDiff

/-- An auxiliary finite law seeing all port names. The output will
be independent of these names. -/
def survey (T : Tree) (r : ℕ) : Measure (T.Question r) :=
  Measure.sum fun i : ℕ => ((2:ℝ≥0∞)⁻¹ ^ i) •
    T.seeds.μ.map (fun x => (⟨x,i⟩ : T.Question r))

instance (T : Tree) (r : ℕ) : IsFiniteMeasure (survey T r) where
  measure_univ_lt_top := by
    rw [survey,Measure.sum_apply_of_countable]
    have he (i : ℕ) : T.seeds.μ.map (fun x => (⟨x,i⟩ : T.Question r)) Set.univ = 1 := by
      erw [Measure.map_apply (ask T r i) MeasurableSet.univ]
      simp only [Set.preimage_univ]
      exact measure_univ
    simp only [smul_apply,he,smul_eq_mul,mul_one,ENNReal.tsum_geometric_two]
    norm_num

theorem survey_all {P : T.Question r → Prop} (hp : ∀ᵐ u ∂survey T r, P u) :
    ∀ᵐ x ∂T.seeds.μ, ∀ i, P ⟨x,i⟩ := by
  refine ae_all_iff.mpr fun i => ae_of_ae_map (ask T r i).aemeasurable ?_
  rw [ae_iff,survey,Measure.sum_apply_of_countable,tsum_eq_zero_iff] at hp
  have hh := hp i
  rw [smul_apply,smul_eq_mul] at hh
  exact ae_iff.mpr ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))))

theorem common {I : Type*} (A : Finset I) (s : I → Set (T.Question r))
    (h : ∀ i, s i ∈ events T r) :
    ∃ D : Scope, ∀ u v : T.Question r, u.see D = v.see D →
      ∀ i ∈ A, (u ∈ s i ↔ v ∈ s i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨.plain .blank,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨D,hd⟩ := ih
    obtain ⟨E,he⟩ := h i
    refine ⟨D.join E,fun u v h j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact he u v ((D.right E).view h)
    exact hd u v ((D.left E).view h) _ hj

theorem near {μ : Measure (T.Question r)} [IsFiniteMeasure μ] {a : ℝ≥0∞}
    (hs : MeasurableSet s₁) (ha : 0 < a) :
    ∃ t ∈ events T r, μ (t ∆ s₁) < a :=
  exists_measure_symmDiff_lt_of_generateFrom_isSetRing (ring _ _)
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr univ_mem,by simp⟩
    rfl hs ha

theorem approximate {μ : Measure (T.Question r)} [IsFiniteMeasure μ] {b : ℝ≥0∞}
    (hg : Measurable g) (hu : ∀ u, UnitProb (g u)) (hs : (Set.range g).Finite) (hb : 0 < b) :
    ∃ B : Plan, B.r = r ∧ μ {u : T.Question r | u.signal B ≠ g u} ≤ b := by
  let A := hs.toFinset
  let a := b/((A.card:ℝ≥0∞)+1)
  have ha : 0 < a := ENNReal.div_pos hb.ne' (by finiteness)
  let s (t : ℝ) := g ⁻¹' {t}
  choose f hf hμ using fun t => near (μ:=μ) (s₁:=s t) (hg (measurableSet_singleton _)) ha
  obtain ⟨D,hD⟩ := common A f hf
  let bad := ⋃ t ∈ A, f t ∆ s t
  have he (u) (h : u ∉ bad) (t) (ht : t ∈ A) : u ∈ f t ↔ g u = t := by
    have hh : u ∉ f t ∆ s t := fun hu => h (Set.mem_iUnion₂.mpr ⟨t,ht,hu⟩)
    rw [Set.mem_symmDiff] at hh
    change ¬ (u ∈ f t ∧ ¬g u = t ∨ g u = t ∧ u ∉ f t) at hh
    tauto
  have eq (u) (hu : u ∈ badᶜ) (v) (hv : v ∈ badᶜ) (h : u.see D = v.see D) : g u = g v := by
    have ht : g u ∈ A := hs.mem_toFinset.mpr (Set.mem_range_self _)
    exact ((he v hv _ ht).mp ((hD u v h _ ht).mp ((he u hu _ ht).mpr rfl))).symm
  obtain ⟨B,h₁,h₂⟩ := make_plan D hs hu eq
  refine ⟨B,h₁,(measure_mono (show {u : T.Question r | u.signal B ≠ g u} ⊆ bad from
    fun u h => by by_contra hh;exact h (h₂ u hh))).trans ?_⟩
  refine (measure_biUnion_finset_le A (fun t => f t ∆ s t)).trans
    ((sum_le_sum (fun t _ => (hμ t).le)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_left (le_add_of_nonneg_right (by simp : (0:ℝ≥0∞) ≤ 1)) a).trans_eq
    (ENNReal.mul_div_cancel (by positivity) (by finiteness))

end
end Bethe.Tree.Question
