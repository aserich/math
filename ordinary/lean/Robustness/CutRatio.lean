module
public import OrdinaryLimits
public import MultiView.ReverseCut

@[expose] public section
open MultiView.Many MultiView.Many.Padding MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open RowLP.Stability hiding extract pad
noncomputable section
namespace RowLP.Width
variable {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]

def proper (V : Type*) [Fintype V] [LinearOrder V] :=
  (univ : Finset (Finset V)).filter (fun U => U.Nonempty ∧ U ≠ univ)

theorem proper_nonempty (V : Type*) [Fintype V] [LinearOrder V] [Nontrivial V] :
    (proper V).Nonempty := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  have ne : ({i} : Finset V) ≠ univ :=
    fun h => hij (mem_singleton.mp (h.symm ▸ mem_univ j)).symm
  exact ⟨{i},mem_filter.mpr ⟨mem_univ _,singleton_nonempty _,ne⟩⟩

def least (f : Finset V → ℝ) : ℝ := (proper V).inf' (proper_nonempty V) f

theorem has_minimum (f : Finset V → ℝ) :
    ∃ B, B.Nonempty ∧ B ≠ univ ∧ f B = least f ∧
      ∀ U, U.Nonempty → U ≠ univ → least f ≤ f U := by
  obtain ⟨B,hB,he⟩ := Finset.exists_mem_eq_inf' (proper_nonempty V) f
  refine ⟨B,(mem_filter.mp hB).2.1,(mem_filter.mp hB).2.2,he.symm,fun U h hs => ?_⟩
  exact inf'_le _ (mem_filter.mpr ⟨mem_univ _,h,hs⟩)

theorem min_le (f g : Finset V → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ B, c * f B ≤ g B) : c * least f ≤ least g := by
  obtain ⟨B,hb,hs,hg,_⟩ := has_minimum g
  obtain ⟨_,_,_,_,hf⟩ := has_minimum f
  rw [← hg]
  exact (mul_le_mul_of_nonneg_left (hf B hb hs) hc).trans (h B)

theorem min_right (f g : Finset V → ℝ) (c : ℝ) (h : ∀ B, f B ≤ c * g B) :
    least f ≤ c * least g := by
  obtain ⟨B,hb,hs,hg,_⟩ := has_minimum g
  obtain ⟨_,_,_,_,hf⟩ := has_minimum f
  rw [← hg]
  exact (hf B hb hs).trans (h B)

variable {J : Type*} [Fintype J] [DecidableEq J] (a : J → V) (R : Matrix J J ℝ)

def infoMin := least (fun B => logCut R (fun j => a j ∈ B))
def energyMin := least (boundary (weightSq a R))

omit [Nontrivial V] in
theorem sandwich (hr : R.PosDef) {h : ℝ} (hh : 0 ≤ h) (hh' : h < 1)
    (hs : Small (Raw.compact a R) h) (B : Finset V) :
    2*(1-h)^2 * logCut R (fun j => a j ∈ B) ≤ boundary (weightSq a R) B ∧
    boundary (weightSq a R) B ≤ 2*(1+h)^2 * logCut R (fun j => a j ∈ B) := by
  have hp := Raw.pad_positive a hr
  have hn := Raw.normalized_pos hp
  have hm : Small (Raw.normalized (pad a R)) h := by
    rw [Raw.compact_identity a hr]
    exact pad_small _ hh hs
  rw [← pad_cut,← Raw.normalized_cut hp,← energy_eq a R hr]
  refine ⟨information_energy _ hn hm hh' B,?_⟩
  rw [← energy_cut _ hn]
  exact reverse_cut hn hm hh (partCoord B)

theorem compare_minima (hr : R.PosDef) {h : ℝ} (hh : 0 ≤ h) (hh' : h < 1)
    (hs : Small (Raw.compact a R) h) :
    2*(1-h)^2 * infoMin a R ≤ energyMin a R ∧
    energyMin a R ≤ 2*(1+h)^2 * infoMin a R :=
  ⟨min_le _ _ _ (by positivity) (fun B => (sandwich a R hr hh hh' hs B).1),
   min_right _ _ _ (fun B => (sandwich a R hr hh hh' hs B).2)⟩

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (o : ∀ n, D n → V) (C : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.compact (o n) (C n)) h)

omit [Nontrivial V] [Fintype V] [LinearOrder V] in
theorem two_sided {f g : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c))
    (bounds : ∀ h : ℝ, 0 < h → h < 1 → ∀ᶠ n in atTop,
      2*(1-h)^2 * f n ≤ g n ∧ g n ≤ 2*(1+h)^2 * f n) :
    Tendsto g atTop (𝓝 (2*c)) := by
  have hi : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hc : Tendsto (fun h : ℝ => 2*(1-h)^2 * c) (𝓝[>] 0) (𝓝 (2*c)) := by
      simpa [ContinuousWithinAt] using
        (show Continuous (fun h : ℝ => 2*(1-h)^2 * c) by fun_prop).continuousWithinAt
          (s:=Set.Ioi 0) (x:=0)
    obtain ⟨h,⟨hh,hh'⟩,hh''⟩ := (hi.and (hc.eventually_const_lt hl)).exists
    filter_upwards [bounds h hh hh', (hf.const_mul _).eventually_const_lt hh'']
      with n h₁ h₂ using lt_of_lt_of_le h₂ h₁.1
  · intro u hu
    have hc : Tendsto (fun h : ℝ => 2*(1+h)^2 * c) (𝓝[>] 0) (𝓝 (2*c)) := by
      simpa [ContinuousWithinAt] using
        (show Continuous (fun h : ℝ => 2*(1+h)^2 * c) by fun_prop).continuousWithinAt
          (s:=Set.Ioi 0) (x:=0)
    obtain ⟨h,⟨hh,hh'⟩,hh''⟩ := (hi.and (hc.eventually_lt_const hu)).exists
    filter_upwards [bounds h hh hh', (hf.const_mul _).eventually_lt_const hh'']
      with n h₁ h₂ using lt_of_le_of_lt h₁.2 h₂

include pop weak in
theorem min_ratio {c : ℝ}
    (hi : Tendsto (fun n => infoMin (o n) (C n) / log n) atTop (𝓝 c)) :
    Tendsto (fun n => energyMin (o n) (C n) / log n) atTop (𝓝 (2*c)) := by
  apply two_sided hi
  intro h hh hh'
  filter_upwards [pop,weak h hh,eventually_gt_atTop (1:ℕ)] with n hr hs hn
  have hl := (log_pos (show (1:ℝ) < n by exact_mod_cast hn)).le
  obtain ⟨ha,hb⟩ := compare_minima (o n) (C n) hr hh.le hh' hs
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right ha hl,div_le_div_of_nonneg_right hb hl⟩

end RowLP.Width
