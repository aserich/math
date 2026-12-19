-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Bridge

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


open Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p N L : ℕ}

lemma Counts.Regular.poisson_bound {α : Type} [Fintype α] {B : ℝ} {G : List α → ℝ}
    (h : Regular G B) (d : ℝ≥0) (P : FiniteLaw α) :
    |randomLength d P G| ≤ B * d := by
  unfold randomLength
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((poisson_integrable_count d).const_mul B)
    (ae_of_all _ (fun k => by rw [Real.norm_eq_abs]; exact h.sample_bound P k))).trans ?_
  rw [integral_const_mul,poisson_mean]

lemma pressure_bound (d : ℝ≥0) (F : Table κ p) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hn : 0 < N) : |poissonGraph d F N / N| ≤ B*d := by
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)),div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  unfold poissonGraph
  refine ((pressure_regular N F hb hf).poisson_bound _ _).trans ?_
  rw [NNReal.coe_mul,NNReal.coe_natCast,mul_assoc]

lemma game_bound (d : ℝ≥0) (F : Table κ p) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (q : Hierarchy (L+1)) (M : Menu L p) :
    |game d F q M| ≤ B*(intensity p d:ℝ) + (intensity p d:ℝ)*B + (d:ℝ)*B := by
  have ht := ((star_regular L F hb hf).map M.v).poisson_bound (intensity p d) M.law
  let : IsProbabilityMeasure (q.toMeasure : Measure (Hierarchy L)) := q.property
  have hm := (meanVal_facts L F hf).2
  have hu : |fieldVal F q M| ≤ B :=
    FiniteLaw.abs_expect_le _ fun i => abs_integral_le_bound fun _ => hm _
  have he : |edge F q| ≤ B := by
    rw [edge_eq F hf q]
    exact abs_integral_le_bound hm
  unfold game
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ht ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg (intensity p d).coe_nonneg]
    exact mul_le_mul_of_nonneg_left hu (intensity p d).coe_nonneg
  · rw [abs_mul,abs_of_nonneg d.coe_nonneg]
    exact mul_le_mul_of_nonneg_left he d.coe_nonneg

def upperValue (d : ℝ≥0) (F : Table κ p) (L : ℕ) :=
  ⨅ q : Hierarchy (L+1), ⨆ M : Menu L p, game d F q M

lemma upperValue_le (d : ℝ≥0) (F : Table κ p) (q : Hierarchy (L+1)) :
    upperValue d F L ≤ ⨆ M : Menu L p, game d F q M := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  apply ciInf_le
  obtain ⟨v,_⟩ := best_direction F hf q q (show (0:ℝ) < 1 by norm_num)
  let M : Menu L p := ⟨1,FiniteLaw.uniform,fun _ => v⟩
  let C := B*(intensity p d:ℝ) + (intensity p d:ℝ)*B + (d:ℝ)*B
  refine ⟨-C,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (abs_le.mp (game_bound d F hb hf x M)).1.trans (le_ciSup
    ⟨C, by rintro _ ⟨W,rfl⟩; exact (abs_le.mp (game_bound d F hb hf x W)).2⟩ M)

lemma game_le (d : ℝ≥0) (F : Table κ p) (q : Hierarchy (L+1)) (M : Menu L p) :
    game d F q M ≤ ⨆ W : Menu L p, game d F q W := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  exact le_ciSup ⟨_, by rintro _ ⟨W,rfl⟩; exact (abs_le.mp (game_bound d F hb hf q W)).2⟩ M

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
