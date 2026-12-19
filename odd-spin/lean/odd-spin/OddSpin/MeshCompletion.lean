module
public import OddSpin.HilbertMesh
public import OddSpin.ApproximateGames

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Identification of the domain with the closure in the article
We allow degenerate adjacent exponents internally to take limits.
The approximants in this theorem have genuine, strictly increasing
cuts and arbitrary Borel nested laws at those cuts. -/
open Moment
variable {x : Box forest}

lemma strict_grid (L : ℕ) : Ladder 0 (grid L ++ [1]) := by
  suffices hh : ∀ l (m : Fin l → ℝ) (u : ℝ), u<1 → (∀ i, u < m i) → StrictMono m →
      (∀ i, m i < 1) → Ladder u (levels m ++ [1]) by
    refine hh _ _ _ zero_lt_one (gridM_pos L) ?_ ?_
    · intro i j hij
      unfold gridM gridExponents
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) (by positivity)
    intro i
    unfold gridM gridExponents
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ i.isLt)
  intro l
  induction l with
  | zero => exact fun _ _ h _ _ _ => ⟨h,rfl⟩
  | succ l ih =>
    intro m u _ hu hm h₁
    exact ⟨hu 0,ih (fun i => m i.succ) _ (h₁ 0) (fun i => hm (Fin.succ_pos i))
      (fun i j h => hm (Fin.succ_lt_succ_iff.mpr h)) (fun i => h₁ i.succ)⟩

lemma record_mark (u : Record) :
    borelBox (injectMark u.mark) = u.box := by
  have he : borelMoment (injectMark u.mark) = moment u.mark OneStep.sign :=
    funext fun _ => funext fun _ => test_injection _ _ _
  rw [borelBox,he]
  rfl

lemma density (hx : x ∈ domain) :
    ∃ w : ℕ → Record, (∀ j, Ladder 0 ((w j).ms ++ [1])) ∧
      InMeanSquare (fun j => (w j).box) x := by
  obtain ⟨u,hu⟩ := hx.2.2
  choose v hv using fun n => approximate_trial (u n)
  have he (n : ℕ) : ∃ L, ∀ i≤n, distAt (row (v n L)).box (u n).box i < 1/((n:ℝ)+1) := by
    have hh : ∀ᶠ L in atTop, ∀ i ∈ Finset.range (n+1),
        distAt (row (v n L)).box (u n).box i < 1/((n:ℝ)+1) :=
      (eventually_all_finite (Finset.range _).finite_toSet).mpr fun i _ =>
        (hv n i).eventually (gt_mem_nhds (by positivity))
    obtain ⟨L,hL⟩ := hh.exists
    exact ⟨L,fun i hi => hL i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose l hl using he
  let w (j) := row (v j (l j))
  refine ⟨w,fun j => strict_grid _,(mean_square_iff (fun j => (w j).cube) hx.1).mpr ?_⟩
  intro i
  have hh := tendsto_one_div_add_atTop_nhds_zero_nat.add (hu i)
  rw [zero_add] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_ge ..) ?_ hh
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (triangleAt (w j).cube (u j).cube hx.1 i).trans (add_le_add (hl _ i hj).le le_rfl)

theorem domain_iff_mesh_closure (hx : Cube x) (hpair : Heat.CDF (pair x)) :
    x ∈ domain ↔ ∃ ms : ℕ → List ℝ, (∀ j, Ladder 0 (ms j ++ [1])) ∧
      ∃ u : ∀ j, Nested (mesh (ms j)), InMeanSquare (fun j => borelBox (u j)) x := by
  constructor
  · intro hm
    obtain ⟨v,hv,he⟩ := density hm
    refine ⟨fun j => (v j).ms,hv,fun j => injectMark (v j).mark,?_⟩
    simpa only [record_mark] using he
  rintro ⟨ms,hm,u,hu⟩
  exact domain_closed (fun j => borel_mem ((hm j).ordered le_rfl) (u j))
    ((mean_square_iff (fun j => borel_cube (u j)) hx).mp hu) hx hpair


end
end OddSpin.Link
