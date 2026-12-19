module
public import Robustness.InformationMargin

@[expose] public section
open MultiView.Many MultiView.Many.Padding MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open RowLP.Stability hiding extract pad
noncomputable section
namespace RowLP.Width
variable {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]

/-- Compare every tuple with one half of each incident true-pair score,
in the original object order. Equivalently, test these prices after any relabeling. -/
def pricesFeasible {J I : Type*} [Fintype J] [DecidableEq J]
    (o : J → V) (C : Matrix J J ℝ) (Z : I → J → ℝ) : Prop :=
  let g (p : Edge V) (i : I) := ∑ d with p.val.1 = o d, ∑ e with p.val.2 = o e,
    whiten o C Z i d * (Raw.compact o C d e * whiten o C Z i e)
  ∀ e : Tuple V I, objective o C Z e ≤
    ∑ p : Edge V, (g p (e p.val.1) + g p (e p.val.2)) / 2

omit [Nontrivial V] in
theorem double_event {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {A B C : Set X} (hs : ∀ x, x ∉ A → x ∉ B → x ∈ C) :
    1 - (μ.real A + μ.real B) ≤ μ.real C := by
  have hw : Set.univ ⊆ C ∪ (A ∪ B) := by
    intro x _
    by_cases h : x ∈ A ∪ B
    · exact Or.inr h
    · exact Or.inl (hs x (fun ha => h (Or.inl ha)) (fun hb => h (Or.inr hb)))
  rw [sub_le_iff_le_add, ← probReal_univ (μ:=μ)]
  exact (measureReal_mono hw).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (o : ∀ n, D n → V) (C : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.compact (o n) (C n)) h)

def draws (n : ℕ) (x : EuclideanSpace ℝ (Fin n × V × D n)) :=
  extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)

include pop weak
/-- The probability statement in Section 1. Wang--Hu Proposition 22(b)
is an input about the prices alone. No independence is assumed. -/
theorem beyond_prices {c : ℝ} (hc : 2 < c)
    (hi : Tendsto (fun n => infoMin (o n) (C n) / log n) atTop (𝓝 c))
    (hWH : Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
      {x | pricesFeasible (o n) (C n) (draws o C n x)}) atTop (𝓝 0)) :
    Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
      {x | ¬ pricesFeasible (o n) (C n) (draws o C n x) ∧ ∀ σ : Orders V (Fin n),
        let w := objective (o n) (C n) (shuffle (o n) σ (draws o C n x))
        let p := Statement.planted r σ
        Statement.admissible p ∧ ∀ z, Statement.admissible z → z ≠ p →
          value w z < value w p}) atTop (𝓝 1) := by
  let ε := (c-2)/2
  have he : 0 < ε := by unfold ε;linarith
  have hi' : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B) := by
    filter_upwards [hi.eventually (lt_mem_nhds (show 2+ε < c by unfold ε;linarith)),
      eventually_gt_atTop (1:ℕ)] with n hn hn' B hb hs
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn')
    exact (lt_div_iff₀ hl |>.mp hn).le.trans
      ((has_minimum (fun U => logCut (C n) (fun j => o n j ∈ U))).choose_spec.2.2.2 B hb hs)
  have ht := tendsto_const_nhds (x:=(1:ℝ)) |>.sub
    (hWH.add (all_perturbations r o C pop weak he hi'))
  rw [zero_add,sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds _
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  apply double_event
  intro x hp ha
  refine ⟨hp,fun σ => ?_⟩
  have hs := of_not_not fun h => ha ⟨σ,h⟩
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  exact ⟨hs.1,hs.2 _ (fun e => by rw [draws,sub_self,abs_zero];positivity)⟩

