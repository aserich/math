module
public import OddSpin.Rounded

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Sequential compactness and completion of the mark space -/

open Set Moment

lemma Record.agrees (x : Record) (i : ℕ) :
    Tree.raw x.box (degree i) =ᵐ[law (degree i)] x.read (degree i) :=
  (valid_ae _).mono fun _ ht => coord_raw _ _ _ ht

lemma Record.distance (x y : Record) (i : ℕ) :
    distAt x.box y.box i =
      ∫ T, |x.read (degree i) T - y.read (degree i) T| ∂law (degree i) := by
  rw [raw_dist x.cube y.cube]
  exact integral_congr_ae (((x.agrees i).sub (y.agrees i)).mono fun _ h => congrArg abs h)

lemma stage_distance (x y : Record) (i r : ℕ) :
    distAt x.box y.box i ≤
      stageError x y (degree i) r + 2*(2*(degree i:ℝ)^4*(1/(r+1:ℝ))) := by
  let k := degree i
  let z := warp (stepDown r)
  let F := fun (x : Record) (T : Shape) => |x.read k (z T)-x.read k T|
  have hi (x : Record) : Integrable (F x) (law k) :=
    (((x.test k |>.comp (step_clock r).meas).sub' (x.test k)).abs).int _
  have hb (x : Record) : ∫ T, F x T ∂law k ≤ 2*(k:ℝ)^4*(1/(r+1:ℝ)) :=
    displacement _ (step_clock r) (step_gap r) x.mark (levels_of_ordered x.grid) k
  have he := add_le_add (hb x) (hb y)
  rw [←two_mul] at he
  rw [x.distance]
  apply le_trans _ (add_le_add le_rfl he)
  have hs := (((x.test k).sub' (y.test k)).abs.comp (step_clock r).meas).int (law k)
  unfold stageError
  have hoo := (hi x).add (hi y)
  change Integrable (fun t => F x t + F y t) (law k) at hoo
  rw [←integral_add (hi _) (hi _),←integral_add hs hoo]
  refine integral_mono (((x.test k).sub' (y.test k)).abs.int _) (hs.add ((hi x).add (hi y))) fun T => ?_
  dsimp only [F, z,k]
  rw [add_left_comm]
  nth_rw 2 [abs_sub_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le ..))

theorem finite_precompact (u : ℕ → Record) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchyBox (fun n => (u (φ n)).box) := by
  obtain ⟨φ,hφ,h⟩ := rounded_limit u
  refine ⟨φ,hφ,fun i ε hε => ?_⟩
  have hq : Tendsto (fun r : ℕ => 2*(2*(degree i:ℝ)^4*(1/(r+1:ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul
      (2*(degree i:ℝ)^4)).const_mul 2
  obtain ⟨r,hr⟩ := (hq.eventually (gt_mem_nhds (half_pos hε))).exists
  have ht := coupled_limit (u ∘ φ) (degree i) r (fun T hv => h _ T hv r)
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  exact ⟨N,fun n hn m hm => (stage_distance _ _ i r).trans_lt
    ((add_lt_add (hN n m hn hm) hr).trans_eq (add_halves _))⟩

/-- All equalities of moment arrays are taken up to null sets. For the
pair coordinate we retain an everywhere monotone representative. -/
def domain : Set (Box forest) :=
  {x | Cube x ∧ Heat.CDF (pair x) ∧ ∃ u : ℕ → Record, Approaches (fun n => (u n).box) x}

lemma Record.mem (x : Record) : x.box ∈ domain :=
  ⟨x.cube,x.profile,fun _ => x,constant_approaches x.box⟩

lemma domain_cube (x : Box forest) (h : x ∈ domain) : Cube x := h.1
lemma domain_profile (x : Box forest) (h : x ∈ domain) : Heat.CDF (pair x) := h.2.1

theorem extract (u : ℕ → Record) :
    ∃ x ∈ domain, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Approaches (fun n => (u (φ n)).box) x := by
  obtain ⟨φ,hφ,h⟩ := finite_precompact u
  obtain ⟨x,hx,he,hb⟩ := complete_cube (fun _ => Record.cube _) h
  exact ⟨x,⟨hx,hb (fun _ => Record.profile _),u ∘ φ,he⟩,φ,hφ,he⟩

lemma near_at {x : Box forest} (hx : x ∈ domain) (j : ℕ) :
    ∃ z : Record, ∀ i ≤ j, distAt z.box x i < 1/((j:ℝ)+1) := by
  obtain ⟨u,hu⟩ := hx.2.2
  have he : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (j+1), distAt (u n).box x i < 1/((j:ℝ)+1) :=
    (eventually_all_finite (Finset.range _).finite_toSet).mpr fun i _ =>
      (hu i).eventually (gt_mem_nhds (by positivity))
  obtain ⟨n,h⟩ := he.exists
  exact ⟨u n,fun i hi => h _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

theorem domain_compact : Precompact domain := by
  intro u hu
  choose z hz using fun j => near_at (hu j) j
  obtain ⟨x,hx,φ,hφ,h⟩ := extract z
  refine ⟨x,hx,φ,hφ,fun i => ?_⟩
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add (h i)
  rw [zero_add] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_ge ..) ?_ hh
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
  dsimp only [Function.comp_apply]
  apply (triangleAt (hu _).1 (z (φ n)).cube hx.1 _).trans
  rw [at_symm (u _) _]
  exact add_le_add (hz (φ n) _ hn).le le_rfl


end
end OddSpin.Layer
