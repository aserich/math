-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Receive

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


lemma any_peak (S : Frame L N) : ∃ u, Peak S u := by
  let B := ∑ x : (Fin N → S.β) × FinitePath S.Ω (L+1), |S.H x.1 x.2|
  have hb (z y) : |S.H z y| ≤ B :=
    Finset.single_le_sum (fun x _ => abs_nonneg (S.H x.1 x.2)) (Finset.mem_univ (z,y))
  apply exists_peak S (C := B+B)
  exact ⟨by unfold B; positivity,fun _ _ _ _ => (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))⟩

def optimum (S : Frame L N) :=
  avg S (any_peak S).choose - penalty L N (any_peak S).choose

lemma le_optimum (S : Frame L N) (u : Kind L → ℝ) (hu : u ∈ Box L) :
    avg S u - penalty L N u ≤ optimum S :=
  (any_peak S).choose_spec.2 u hu

theorem optimum_error (S : Frame L N) :
    plain S - 2*scoreScale N ≤ optimum S ∧ optimum S ≤ plain S + scoreScale N := by
  let u := (any_peak S).choose
  have hp := penalty_bound _ N (any_peak S).choose_spec.1
  have hd := abs_le.mp (avg_diff S u)
  unfold optimum
  unfold u at hd
  constructor <;> linarith

theorem replace_one (S : State κ L N b p) (R : Rate p) (i : Cell N b) (hi : Vacant S i)
    (F : Table κ p) {B C ε : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (hc : Stable (S.frame R) C) (hn : 0 < N)
    (h : MoveProperty L N C (2*B) F ε) (q : Hierarchy (L+1)) :
    ∃ v, optimum ((attach S i F).frame R) - R.r*edge F q ≤
      optimum ((receive S i F v).frame R) - R.u*field F q v + R.r*ε := by
  let u := (any_peak ((attach S i F).frame R)).choose
  have hu : Peak ((attach S i F).frame R) u := (any_peak _).choose_spec
  obtain ⟨v,hv⟩ := select _ h hc hn (reservoir_room S R i F hb hf hn u hu) q
  refine ⟨v,?_⟩
  have hm := le_optimum ((receive S i F v).frame R) u hu.1
  have he : optimum ((attach S i F).frame R) =
      avg ((attach S i F).frame R) u - penalty L N u := rfl
  have ht := mul_lt_mul_of_pos_left hv R.positive
  have hw := attach_avg S R i hi F u
  have hz := receive_avg S R i hi F v u
  unfold Rate.u at hz ⊢
  linarith

#print axioms replace_one

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
