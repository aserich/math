module
public import OddSpin.BoxAlgebra

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Countable averaging in the common domain -/
open Moment Set
variable {x : Box forest} {u : ℕ → Box forest}

lemma domain_closed (hu : ∀ n, u n ∈ domain) (h : Approaches u x)
    (hx : Cube x) (hp : Heat.CDF (pair x)) : x ∈ domain := by
  obtain ⟨z,hz,φ,hφ,he⟩ := domain_compact _ hu
  exact domain_equiv hz hx hp (unique_limit (u:=u ∘ φ) (fun _ => (hu _).1)
    hz.1 hx he (tendsto_at h hφ.tendsto_atTop))

lemma domain_convex : Convex ℝ domain := by
  intro x hx y hy a b ha hb h
  have he : a = 1-b := by linarith
  rw [he]
  exact domain_mix hx hy (show b ∈ Icc (0:ℝ) 1 from ⟨hb,by linarith⟩)

lemma mean_finite {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (μ : Measure X) [IsProbabilityMeasure μ] {F : X → Box forest} (h : ∀ j, F j ∈ domain) :
    expected μ F ∈ domain := by
  have he : expected μ F = ∑ j, μ.real {j} • F j := by
    funext i t
    simp only [expected,Finset.sum_apply,Pi.smul_apply]
    exact integral_fintype (Replica.bounded .of_discrete (fun n => (h n).1.bd i t))
  rw [he]
  apply domain_convex.sum_mem (fun _ _ => measureReal_nonneg) _ (fun _ _ => h _)
  simp [sum_measureReal_singleton]

def capIndex (r n : ℕ) : Fin (r+1) := ⟨min r n,by omega⟩

theorem mean_natural (μ : Measure ℕ) [IsProbabilityMeasure μ] (hu : ∀ n, u n ∈ domain) :
    expected μ u ∈ domain := by
  let z := fun r => expected (μ.map (capIndex r)) (fun i => u i.val)
  have hz (r : ℕ) : z r ∈ domain := by
    have : IsProbabilityMeasure (μ.map (capIndex r)) :=
      by constructor; simp [Measure.map_apply Measurable.of_discrete]
    exact mean_finite _ fun _ => hu _
  have hx := expected_bdd μ (F:=u) (fun n => (hu n).1)
  have hp : Heat.CDF (pair (expected μ u)) := by
    refine ⟨⟨hx.pair_meas,fun t => ⟨integral_nonneg (fun n => ((hu n).2.1.range t).1),
      (le_abs_self _).trans (hx.pair_bd t)⟩⟩,?_⟩
    intro s t hst
    exact integral_mono (Replica.bounded .of_discrete (fun n => (hu n).1.pair_bd s))
      (Replica.bounded .of_discrete (fun n => (hu n).1.pair_bd t)) fun n =>
        (hu n).2.1.mono hst
  refine domain_closed hz (fun i => ae_approach (fun n => (hz n).1) hx i ?_) hx hp
  refine Eventually.of_forall fun t => ?_
  have he (r : ℕ) : z r i t = ∫ n, u (min r n) i t ∂μ :=
    integral_map (f:=fun j : Fin (r+1) => u j.val i t)
      (Measurable.of_discrete.aemeasurable (f:=capIndex r)) .of_discrete
  simp only [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun _ => .of_discrete
  · exact integrable_const _
  · exact fun r => Eventually.of_forall fun n =>
      (Real.norm_eq_abs _).trans_le ((hu _).1.bd i t)
  exact Eventually.of_forall fun n => tendsto_const_nhds.congr'
    ((eventually_ge_atTop n).mono fun i hi => by simp [min_eq_right hi])

theorem Record.out_mem (z : Record) (c : ℝ) {a : ℝ} (ha : Tiny a) :
    z.out c ha ∈ domain := by
  apply mean_natural
  intro n
  exact (Record.mk _ z.grid (posterior (copiesOf ha z.mark n))).mem


end
end OddSpin.Layer
