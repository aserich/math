module
public import Cycles.Code
public import Mathlib.Data.Fintype.Sort

@[expose] public section
namespace Cycles.Labels
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Classical

variable {I : Type} [Fintype I]

def key (t : I → ℝ) (i : I) := toLex (t i,Fintype.equivFin I i)
theorem key_inj (t : I → ℝ) : Function.Injective (key t) :=
  fun _ _ h => (Fintype.equivFin I).injective (congrArg Prod.snd (toLex.injective h))

/-- Priority permutation, with deterministic tie breaking on a null set. -/
def rank (t : I → ℝ) : Priority I :=
  let _ := LinearOrder.lift' (key t) (key_inj t)
  (monoEquivOfFin I rfl).symm.toEquiv

theorem rank_key (t : I → ℝ) (i j : I) :
    rank t i < rank t j ↔ t i < t j ∨ t i = t j ∧ Fintype.equivFin I i < Fintype.equivFin I j := by
  let _ := LinearOrder.lift' (key t) (key_inj t)
  exact ((monoEquivOfFin I rfl).symm.lt_iff_lt).trans (Prod.Lex.toLex_lt_toLex
    (x := (t i,Fintype.equivFin I i)) (y := (t j,Fintype.equivFin I j)))

theorem rank_lt {t : I → ℝ} {i j : I} (h : t i < t j) : rank t i < rank t j :=
  (rank_key t i j).mpr (Or.inl h)

theorem rank_iff {t : I → ℝ} (ht : Function.Injective t) (i j : I) :
    rank t i < rank t j ↔ t i < t j := by
  rw [rank_key]
  exact or_iff_left (fun h => h.2.ne (congrArg _ (ht h.1)))

theorem unique {r s : Priority I} (h : ∀ i j, r i < r j ↔ s i < s j) : r = s := by
  have aux (a b : Priority I) (h : ∀ i j, a i < a j ↔ b i < b j) (i : I) : a i ≤ b i := by
    have hm : StrictMono (fun j => b (a.symm j)) := by
      intro j k hj
      exact (h _ _).mp (by simpa)
    simpa using hm.id_le (a i)
  exact Equiv.ext fun i => le_antisymm (aux r s h i) (aux s r (fun j k => (h j k).symm) i)

theorem rank_code : Code (rank (I := I)) := by
  intro r
  have he : {t : I → ℝ | rank t = r} =
      {t | ∀ i j, (t i < t j ∨ t i = t j ∧ Fintype.equivFin I i < Fintype.equivFin I j)
        ↔ r i < r j} := by
    ext t
    simp only [Set.mem_ofPred_eq,← rank_key]
    exact ⟨fun e i j => by rw [e],unique⟩
  rw [he]
  refine ms_all fun i => ms_all fun j => MeasurableSet.iff ?_ (ms_const _)
  exact (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
    ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).inter (ms_const _))

theorem rank_perm {t : I → ℝ} (h : Function.Injective t) (e : Equiv.Perm I) :
    rank (t ∘ e) = e.trans (rank t) := by
  apply unique
  intro i j
  rw [rank_iff (h.comp e.injective),Equiv.trans_apply,Equiv.trans_apply,rank_iff h]
  rfl

theorem rank_mass (r s : Priority I) :
    (cube I).real {t | rank t = r} = (cube I).real {t | rank t = s} := by
  let e := s.trans r.symm
  have hm := subcube e e.injective
  have he : {t | rank t = r} =ᵐ[cube I] (fun t => t ∘ e) ⁻¹' {t | rank t = s} := by
    filter_upwards [distinct] with t ht
    change rank t = r ↔ rank (t ∘ e) = s
    rw [rank_perm ht e]
    constructor
    · intro h
      rw [h]; ext i; simp [e]
    intro h
    apply Equiv.ext
    intro i
    have h' := Equiv.congr_fun h (e.symm i)
    simpa [e] using h'
  have hmap := Measure.map_apply (μ := cube I) hm.measurable (rank_code s)
  rw [hm.map_eq] at hmap
  exact congrArg ENNReal.toReal ((measure_congr he).trans hmap.symm)

variable [DecidableEq I]

theorem rank_law : (rank_code (I := I)).law (cube I) = Dist.uniform _ := by
  let d := (rank_code (I := I)).law (cube I)
  apply Dist.ext
  intro r
  have he : (Fintype.card (Priority I) : ℝ) * d r = 1 := by
    have h : ∑ _ : Priority I, d r = ∑ s, d s :=
      sum_congr rfl (fun s _ => rank_mass r s)
    simpa using h
  change d r = (Fintype.card (Priority I) : ℝ)⁻¹
  exact eq_inv_of_mul_eq_one_right he

theorem integrate_rank (f : Priority I → ℝ) :
    ∫ t, f (rank t) ∂cube I = (Dist.uniform _).E f := by
  rw [← rank_code.expect (cube I) f,rank_law]

end
end Cycles.Labels
