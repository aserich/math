module
public import Robustness.Relabel

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Limits for the selected transposition and the lower bound. -/

def Minimum {D : Type*} [Fintype D] [DecidableEq D]
    (C : Joint V D) (B : Finset V) (a : ℝ) : Prop :=
  B.Nonempty ∧ B ≠ univ ∧ boundary (energy (Raw.normalized C)) B = a ∧
  ∀ U : Finset V, U.Nonempty → U ≠ univ → a ≤ boundary (energy (Raw.normalized C)) U

theorem attained {D : Type*} [Fintype D] [DecidableEq D] [Nontrivial V]
    (C : Joint V D) : ∃ B a, Minimum C B a := by
  let S := (univ : Finset (Finset V)).filter (fun U => U.Nonempty ∧ U ≠ univ)
  have he : S.Nonempty := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne V
    have ne : ({i} : Finset V) ≠ univ :=
      fun h => hij (mem_singleton.mp (h.symm ▸ mem_univ j)).symm
    exact ⟨{i},mem_filter.mpr ⟨mem_univ _,singleton_nonempty _,ne⟩⟩
  obtain ⟨B,hB,hm⟩ := S.exists_min_image (boundary (energy (Raw.normalized C))) he
  exact ⟨B,_,(mem_filter.mp hB).2.1,(mem_filter.mp hB).2.2,rfl,
    fun U h hs => hm U (mem_filter.mpr ⟨mem_univ _,h,hs⟩)⟩

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (C : ∀ n, Joint V (D n))
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.normalized (C n)) h)

abbrev generator (C : ∀ n, Joint V (D n)) (n : ℕ) := Raw.generation (Fin n) (C n)
abbrev blocks (C : ∀ n, Joint V (D n)) (n : ℕ) := pairs (Raw.normalized (C n))
abbrev draws (V : Type*) (D : ℕ → Type*) [Fintype V] [∀ n, Fintype (D n)] (n : ℕ) :=
  stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))

include pop weak

theorem nearest {a : ℕ → ℝ} {B : ℕ → Finset V}
    (cut : ∀ᶠ n in atTop, Minimum (C n) (B n) (a n))
    (ha : ∀ᶠ n : ℕ in atTop, log n ≤ a n) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => (draws V D n).real
      {x | ¬NearSwap r (weight (observed (generator C n) (blocks C n) x)) (B n)
        (a n/2-(1-z)*√(a n*log n))}) atTop (𝓝 0) := by
  let h := min (z/16) (1/32)
  have hp : 0 < h := lt_min (by positivity) (by norm_num)
  have hb : h ≤ 1/32 := min_le_right _ _
  have hs : 16*h ≤ z := by linarith only [show h ≤ z/16 from min_le_left _ _]
  obtain ⟨ρ,η,hr⟩ := radii V hp hb
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (loss_tendsto hp)
  filter_upwards [pop,weak ρ hr.pos,cut,ha,eventually_ge_atTop (2:ℕ)] with n hc hh hm hn hn'
  exact near_swap_bound r hn' (Raw.cross hc) (Raw.close hc hh) hr hm.2.2.1 hn hp hb hs

theorem lower_limit (a : ℕ → ℝ) {ε : ℝ} (he : 0 < ε)
    (sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n)
    (signal : ∀ᶠ n in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      a n ≤ boundary (energy (Raw.normalized (C n))) B) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => (draws V D n).real
      {x | ¬Protected r (weight (observed (generator C n) (blocks C n) x))
        (a n/2-(1+z)*√(a n*log n))}) atTop (𝓝 0) := by
  refine leading r (generator C) (blocks C) ?_ ?_ a he sep signal hz
  · exact pop.mono fun _ hc => Raw.cross hc
  · intro h hh
    filter_upwards [pop,weak h hh] with n hc hs
    exact Raw.close hc hs


end
end RowLP.Stability

