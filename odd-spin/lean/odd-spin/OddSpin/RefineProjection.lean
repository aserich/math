module
public import OddSpin.BorelTesting
public import OddSpin.TreeCompact

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Projection to fewer levels (Lemma 2.2)
The empirical fan approximates all conditional moments with *one*
law. Compactness of the nested probability space gives an exact mark.
This proof does not require an infinite-array representation theorem
or a separate de Finetti axiom. -/
open Set OneStep Moment
variable {ms ds : List ℝ} {x : Box forest}

lemma project_limit (hm : Ladder 0 (ms++[1]))
    (u : ℕ → Record) (z : ℕ → Shape → ℝ)
    (hu : ∀ i T, Good (degree i) T →
      Tendsto (fun j => retainedAvg (degree i) ms (Tree.raw (u j).box (degree i)) T)
        atTop (𝓝 (z (degree i) T))) :
    ∃ y : Nested (mesh ms), ∀ i T, Good (degree i) T →
      borelMoment y (degree i) T = z (degree i) T := by
  choose v hv using fun n => (u n).approx_retained hm (n+1)
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq (fun n => injectMark (v n))
  refine ⟨y,fun i T ht => ?_⟩
  have hb : Tendsto (fun n : ℕ =>
      2 * ((ms++[1]).length * (degree i:ℝ)^2 / (↑(n+1):ℝ))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (↑(n+1):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero] using (tendsto_const_nhds
      (x:=(ms++[1]).length * (degree i:ℝ)^2)).div_atTop hh |>.const_mul 2
  have h : Tendsto (fun j => moment (v j) sign (degree i) T) atTop (𝓝 (z (degree i) T)) := by
    refine tendsto_of_tendsto_of_dist (hu i T ht)
      (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hb)
    rw [dist_comm,Real.dist_eq]
    exact hv j i T ht
  exact tendsto_nhds_unique (atomic_test (z:=v ∘ φ) hy _ T) (h.comp hφ.tendsto_atTop)

def ProjectsOn (F : ℕ → Shape → ℝ) (ms : List ℝ) (y : Nested (mesh ms)) :=
  ∀ i, (∀ T, Good (degree i) T → borelMoment y (degree i) T =
    retainedAvg (degree i) ms (F (degree i)) T) ∧
    ∀ g, Reads (degree i) ms g →
      ∫ T, g T * (F (degree i) T - borelMoment y (degree i) T) ∂law (degree i) = 0

lemma projectsOn_of_avg {F : ℕ → Shape → ℝ} {y : Nested (mesh ms)}
    (hi : ∀ i, Integrable (F (degree i)) (law (degree i)))
    (hb : ∀ i T, |F (degree i) T| ≤ 1)
    (hy : ∀ i T, Good (degree i) T → borelMoment y (degree i) T =
      retainedAvg (degree i) ms (F (degree i)) T) : ProjectsOn F ms y := by
  refine fun i => ⟨hy i,fun g hg => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (observe_orthogonal (hi i) (hb i) hg)
  filter_upwards [good_ae _] with T ht
  simp only [hy _ _ ht]

/-- Removing arbitrarily many levels at once. In fact the two lists
need not be nested: conditioning is on a common continuous tree. -/
theorem projection_to_fewer_levels (hd : Ladder 0 (ds++[1]))
    (hm : Ladder 0 (ms++[1])) (x : Nested (mesh ds)) :
    ∃ y, ProjectsOn (borelMoment x) ms y := by
  obtain ⟨v,hv⟩ := atomic_seq x
  let u (j : ℕ) : Record := ⟨ds,hd.ordered le_rfl,v j⟩
  obtain ⟨y,hy⟩ := project_limit hm u (fun n => retainedAvg n ms (borelMoment x n))
    (fun i T _ => borel_condition hv i ms T)
  exact ⟨y,projectsOn_of_avg (fun _ => (borel_reads _ _).int _) (fun _ => borel_bound _ _) hy⟩



lemma closure_condition {u : ℕ → Record} (hx : Cube x)
    (hu : Approaches (fun n => (u n).box) x) (i : ℕ) (ms : List ℝ) (T : Shape) :
    Tendsto (fun j => retainedAvg (degree i) ms (Tree.raw (u j).box (degree i)) T)
      atTop (𝓝 (retainedAvg (degree i) ms (Tree.raw x (degree i)) T)) := by
  have hi := (raw_test hx (degree i)).int (law (degree i))
  unfold retainedAvg
  refine Tendsto.div_const ?_ _
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => ?_) (hu i))
  have hj := (raw_test (u j).cube (degree i)).int (law (degree i))
  dsimp only [portion]
  rw [← integral_sub hj.restrict hi.restrict,raw_dist (u j).cube hx]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => abs_nonneg _) (hj.sub hi).abs

/-- The same projection exists on the full moment completion. -/
theorem projection_from_closure (hx : x ∈ domain) (hm : Ladder 0 (ms++[1])) :
    ∃ y, ProjectsOn (Tree.raw x) ms y := by
  obtain ⟨u,hu⟩ := hx.2.2
  obtain ⟨y,hy⟩ := project_limit hm u (fun n => retainedAvg n ms (Tree.raw x n))
    (fun i T _ => closure_condition hx.1 hu i ms T)
  exact ⟨y,projectsOn_of_avg (fun _ => (raw_test hx.1 _).int _) (fun _ => raw_bd hx.1 _) hy⟩

end
end OddSpin.Layer
