module
public import Robustness.OpenLaw
public import RowLP.Triangles

@[expose] public section
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open scoped MatrixOrder
noncomputable section
namespace RowLP.Optimum
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {ρ h : ℝ}
variable {Z : Set (Tuple V I → ℝ)} {w u z : Tuple V I → ℝ} (a : V)

def best (Z : Set (Tuple V I → ℝ)) (w : Tuple V I → ℝ) :=
  sSup (value w '' Z)

def integral (a : V) : Set (Tuple V I → ℝ) :=
  Set.range fun σ : Orders V I => plan σ (truth a)

theorem integral_partition : integral (I:=I) a ⊆ {z | Feasible z} := by
  rintro _ ⟨σ,rfl⟩
  exact feasible σ (truth_feasible a)

theorem partition_rows : {z : Tuple V I → ℝ | Feasible z} ⊆ {z | Rows z} := by
  intro z hz
  exact ⟨hz.nonneg,hz.rows⟩

include a
theorem value_dist (hz : Rows z) (w u : Tuple V I → ℝ) :
    value w z - value u z ≤ (Fintype.card I:ℝ) * dist w u := by
  rw [← Separation.total hz a,value,value,← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro e _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (w-u) e)) (hz.nonneg e)

theorem bounded (hr : Z ⊆ {z | Rows z}) (w : Tuple V I → ℝ) : BddAbove (value w '' Z) := by
  refine ⟨Fintype.card I * dist w 0,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  simpa [value] using value_dist a (hr hz) w 0

theorem higher (hr : Z ⊆ {z | Rows z}) (hz : z ∈ Z) : value w z ≤ best Z w :=
  le_csSup (bounded a hr _) (Set.mem_image_of_mem _ hz)

theorem attained (hr : Z ⊆ {z | Rows z}) {r : ℝ} (hz : ∃ z ∈ Z, value w z = r)
    (hu : ∀ z ∈ Z, value w z ≤ r) : best Z w = r := by
  obtain ⟨z,hm,rfl⟩ := hz
  refine le_antisymm (csSup_le ⟨_,Set.mem_image_of_mem (value w) hm⟩ ?_) (higher a hr hm)
  rintro _ ⟨t,ht,rfl⟩
  exact hu t ht

theorem change (hr : Z ⊆ {z | Rows z}) (hn : Z.Nonempty) (w u : Tuple V I → ℝ) :
    best Z w - best Z u ≤ (Fintype.card I:ℝ) * dist w u := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (hn.image _)
  rintro _ ⟨z,hz,rfl⟩
  exact (sub_le_iff_le_add.mp (value_dist a (hr hz) w u)).trans
    (add_le_add le_rfl (higher a hr hz))

theorem lipschitz (hr : Z ⊆ {z | Rows z}) (hn : Z.Nonempty) :
    LipschitzWith (Fintype.card I) (best Z) := by
  refine LipschitzWith.of_dist_le_mul fun w u => ?_
  rw [Real.dist_eq]
  push_cast
  exact abs_sub_le_iff.mpr ⟨change a hr hn w u, by rw [dist_comm]; exact change a hr hn u w⟩


def relaxed (w : Tuple V I → ℝ) := best {z | Rows z} w
def partitioned (w : Tuple V I → ℝ) := best {z | Feasible z} w
def discrete (a : V) (w : Tuple V I → ℝ) := best (integral a) w

theorem integral_le (w : Tuple V I → ℝ) : discrete a w ≤ partitioned w := by
  apply csSup_le ((Set.range_nonempty _).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact higher a partition_rows (integral_partition a hz)

theorem cont (C : Joint V D) :
    Continuous (relaxed ∘ Statement.score (I:=I) C) ∧
    Continuous (partitioned ∘ Statement.score (I:=I) C) ∧
    Continuous (discrete a ∘ Statement.score (I:=I) C) := by
  refine ⟨(lipschitz a (Set.Subset.refl _) ⟨_,diagonal_rows a⟩).continuous.comp
    (Common.score_continuous C), (lipschitz a partition_rows ⟨_,truth_feasible a⟩).continuous.comp
      (Common.score_continuous C), (lipschitz a ((integral_partition a).trans partition_rows)
        (Set.range_nonempty _)).continuous.comp (Common.score_continuous C)⟩

theorem positive_gap {C : Joint V D} (hc : C.PosDef)
    (y : Coord V I D → ℝ) (hy : partitioned (Statement.score C y) < relaxed (Statement.score C y)) :
    0 < stdGaussian (EuclideanSpace ℝ (Input V I D)) {x |
      let w := Statement.score C (synth I C *ᵥ x.ofLp)
      partitioned w < relaxed w ∧ discrete a w < relaxed w} := by
  obtain ⟨hr,hp,hd⟩ := cont (I:=I) a C
  have ho := (isOpen_lt hp hr).inter (isOpen_lt hd hr)
  exact Common.open_event hc ho ⟨y,hy,(integral_le a _).trans_lt hy⟩

theorem exact_triple {v r : ℝ} (h : ((∃ z, Rows z ∧ value w z = v) ∧
    (∀ z, Rows z → value w z ≤ v)) ∧ ((∃ z, Feasible z ∧ value w z = r) ∧
    (∀ z, Feasible z → value w z ≤ r)))
    (σ : Orders V I) (hw : value w (plan σ (truth a)) = r) :
    relaxed w = v ∧ partitioned w = r ∧ discrete a w = r := by
  exact ⟨attained a (Set.Subset.refl _) h.1.1 h.1.2,
    attained a partition_rows h.2.1 h.2.2,
    attained a ((integral_partition a).trans partition_rows)
      ⟨_,⟨σ,rfl⟩,hw⟩ (fun z hz => h.2.2 z (integral_partition a hz))⟩

