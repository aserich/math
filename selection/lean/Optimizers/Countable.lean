module
public import Optimizers.RegularTime

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem at_kink (H : Window W a b) (ht : 0 < t)
    (h : ¬ DifferentiableAt ℝ (profile p W) t) :
    ∃ (μ ν : Trial Q) (r : ℚ), Attains p W t μ ∧ Attains p W t ν ∧
      energy W μ < r ∧ (r:ℝ) < energy W ν := by
  obtain ⟨μ,hf,hg,_⟩ := (optimum H ht.le p).1
  have hm : Attains p W t μ := ⟨hf,hg⟩
  obtain ⟨ν,hν,hne⟩ : ∃ ν, Attains p W t ν ∧ energy W ν ≠ energy W μ := by
    by_contra! h'
    exact h (equal_slopes H ht hm h').differentiableAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r,hr⟩ := exists_rat_btwn hlt
    exact ⟨ν,μ,r,hν,hm,hr⟩
  · obtain ⟨r,hr⟩ := exists_rat_btwn hgt
    exact ⟨μ,ν,r,hm,hν,hr⟩

theorem ordered_slopes (H : Window W a b) (ht : 0 ≤ t) (hs : t < s)
    (hm : Attains p W t μ) (hn : Attains p W s ν) :
    energy W μ ≤ energy W ν := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  linarith [tangent H ht (ht.trans hs.le) hm,tangent H (ht.trans hs.le) ht hn]

theorem kinks (H : Window W a b) (p : Dist Q) :
    {t | 0 < t ∧ ¬ DifferentiableAt ℝ (profile p W) t}.Countable := by
  let D := {t | 0 < t ∧ ¬ DifferentiableAt ℝ (profile p W) t}
  choose μ ν r hm hn hl hr using
    (fun t : D => at_kink H t.property.1 t.property.2)
  have inc (s t : D) (h : s.val < t.val) : r s < r t := by
    have e := (hr s).trans_le (ordered_slopes H s.property.1.le h (hn s) (hm t))
    exact_mod_cast e.trans (hl t)
  have hi : Function.Injective r := by
    intro s t e
    rcases lt_trichotomy s.val t.val with l | eq | g
    · exact ((inc s t l).ne e).elim
    · exact Subtype.ext eq
    · exact ((inc t s g).ne e.symm).elim
  exact Set.countable_coe_iff.mp hi.countable

theorem convex (H : Window W a b) (p : Dist Q) :
    ConvexOn ℝ (Set.Ici 0) (profile p W) := by
  refine ⟨convex_Ici _,?_⟩
  intro t ht u hu α β ha hb h
  change 0 ≤ t at ht
  change 0 ≤ u at hu
  simp only [smul_eq_mul]
  have hy : 0 ≤ α*t+β*u := by positivity
  obtain ⟨μ,hf,hc,_⟩ := (optimum H hy p).1
  have he : Attains p W (α*t+β*u) μ := ⟨hf,hc⟩
  have ht' := mul_le_mul_of_nonneg_left (tangent H hy ht he) ha
  have hu' := mul_le_mul_of_nonneg_left (tangent H hy hu he) hb
  calc
    _ = α * (profile p W (α*t+β*u) + (t-(α*t+β*u))*energy W μ) +
          β * (profile p W (α*t+β*u) + (u-(α*t+β*u))*energy W μ) := by
            linear_combination ((α*t+β*u)*energy W μ - profile p W (α*t+β*u)) * h
    _ ≤ _ := add_le_add ht' hu'

end
end Selection.Optimizers
