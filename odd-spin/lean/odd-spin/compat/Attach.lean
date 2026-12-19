-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Draw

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


lemma attach_block (S : State κ L N b p) (R : Rate p) (i : Cell N b) (hi : Vacant S i)
    (F : Table κ p) (u : Kind L → ℝ) (t : Tail L N) :
    block ((attach S i F).frame R) u t - block (S.frame R) u t =
    R.r * (iid N b (drawLaw R N)).expect (physicalGain (S.frame R) u F t) := by
  let G := fun (z : Supply κ N b p) (d : Draw κ N p) =>
    view (S.frame R) u t (fun w => S.H z w + physicalCost S d F w)
  have hg (z d e) : G (refill z i d) e = G z e := by unfold G; rw [hi]
  change (iid N b (drawLaw R N)).expect (fun z => G z (fetch z i)) -
    (iid N b (drawLaw R N)).expect (fun z => view (S.frame R) u t (S.H z)) = _
  rw [fresh _ i G hg,← FiniteLaw.expect_sub,← FiniteLaw.expect_mul_left]
  apply FiniteLaw.expect_congr
  intro z
  let a := view (S.frame R) u t (S.H z)
  let g := expose (S.frame R) u F t z
  have he (d : Draw κ N p) : G z d = if d.real then g d.sign d.edge else a := by
    unfold G physicalCost
    split_ifs
    · rfl
    · simp only [add_zero]; rfl
  rw [funext he]
  exact real_mean R g a

theorem attach_avg (S : State κ L N b p) (R : Rate p) (i : Cell N b) (hi : Vacant S i)
    (F : Table κ p) (u : Kind L → ℝ) :
    avg ((attach S i F).frame R) u - avg (S.frame R) u =
    R.r * stepAvg (S.frame R) (physicalGain (S.frame R) u F) := by
  unfold avg stepAvg
  rw [← integral_sub (block_integrable _ _) (block_integrable _ _),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (attach_block S R i hi F u))

lemma attach_diff (S : State κ L N b p) (R : Rate p) (i : Cell N b)
    (F : Table κ p) {B : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (u : Kind L → ℝ) :
    |avg ((attach S i F).frame R) u - avg (S.frame R) u| ≤ B := by
  unfold avg
  rw [← integral_sub (block_integrable _ _) (block_integrable _ _)]
  apply abs_integral_le_bound
  intro t
  change |(iid N b (drawLaw R N)).expect (fun z => view (S.frame R) u t
    (fun w => S.H z w + physicalCost S (fetch z i) F w)) -
      (iid N b (drawLaw R N)).expect (fun z => view (S.frame R) u t (S.H z))| ≤ _
  rw [← FiniteLaw.expect_sub]
  apply FiniteLaw.abs_expect_le
  intro z
  unfold view root
  apply backwardLog_stability _ _ _ (gridExponents_pos L)
  intro w
  unfold HeterogeneousMarks.logWeight
  dsimp only
  rw [add_sub_add_right_eq_sub,add_sub_cancel_left]
  unfold physicalCost
  split_ifs
  · exact hf _ _
  · rw [abs_zero]; exact hb

lemma reservoir_room (S : State κ L N b p) (R : Rate p) (i : Cell N b)
    (F : Table κ p) {B : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (hn : 0 < N) (u : Kind L → ℝ) (h : Peak ((attach S i F).frame R) u) :
    Room (S.frame R) u (2*B) := by
  refine ⟨h.1,fun v hv => ?_⟩
  have hs : (1:ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*B)
  linarith [(abs_le.mp (attach_diff S R i F hb hf v)).1,
    (abs_le.mp (attach_diff S R i F hb hf u)).2,h.2 v hv]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
