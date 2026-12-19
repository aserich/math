module
public import OddSpin.PhysicalLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Selection-free versions of the phase estimates

The time variation tests an optimizer of the game. A least *fixed*
point automatically has this property, even if the optimizer depends
discontinuously on the amplitude. In particular, "sufficiently small"
in the projection theorem can be chosen before the minimizer.
-/
open Set OneStep Moment
variable {k : ℕ} {a c : ℝ} {x : Box forest}

lemma attained_for (hc : 0 < c) (hk : 0 < k) (ha : Tiny a) :
    ∃ z, Solution k c a z := by
  let b := Real.sqrt (c / ((k:ℝ)+1))
  have hb : 0 < b := by unfold b; positivity
  have he : ((k:ℝ)+1) * b^2 = c := by
    unfold b
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h := Link.physical_equilibrium hk hb ha
  rw [he] at h
  obtain ⟨z,hz,_⟩ := h
  exact ⟨z,hz⟩

/-- At the least stationary value, the original mark game is minimized. -/
theorem least_iff_solution (hc : 0 < c) (hk : 0 < k) (ha : Tiny a) :
    LeastFixed k c a x ↔ Solution k c a x := by
  refine ⟨fun h => ?_,fun h => h.transfer hc ha hk h.2.left (fun _ => .rfl)⟩
  obtain ⟨z,hz⟩ := attained_for hc hk ha
  have ht := fun y hy => strict_touch hc ha hk h.1 h.2.1 (y:=y) hy
  refine ⟨h.2.1,h.1,domain_pow h.1 k hk,fun y hy => (ht y hy).1,
    fun y hy => (ht y hy).2,?_⟩
  intro v hv
  obtain ⟨w,hw,hm⟩ := hz.2.best v hv
  exact ⟨w,hw,(h.2.2 z hz.2.left hz.1).trans hm⟩

/-- A bad choice whenever possible would be a bad selection. -/
lemma uniform_selection {α β : Type} {l : Filter α} [l.NeBot]
    {P Q : α → β → Prop} (hp : ∀ᶠ i in l, ∃ y, P i y)
    (h : ∀ u : α → β, (∀ᶠ i in l, P i (u i)) → ∀ᶠ i in l, Q i (u i)) :
    ∀ᶠ i in l, ∀ y, P i y → Q i y := by
  classical
  have hu : ∀ᶠ i in l, ∃ z, P i z ∧ (Q i z → ∀ y, P i y → Q i y) := by
    filter_upwards [hp] with i hi
    by_cases H : ∀ y, P i y → Q i y
    · obtain ⟨z,hz⟩ := hi
      exact ⟨z,hz,fun _ => H⟩
    push Not at H
    obtain ⟨z,hz,hn⟩ := H
    exact ⟨z,hz,fun hq => (hn hq).elim⟩
  obtain ⟨u,hu⟩ := choose_eventually hu
  filter_upwards [hu,h u (hu.mono fun _ v => v.1)] with i hi hq using hi.2 hq

/-- Proposition 12.3, with the cutoff chosen by the pair profile
and a single interval valid for every minimizing cavity fixed point. -/
theorem project_every (A : Heat.Reference k) (hk : 2 ≤ k) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x, LeastFixed k A.c a x →
      let m := (A.mark (pair x)).val
      m ∈ Ioo (0:ℝ) 1 ∧ Same x (proj (forestCut m) m x) ∧
        ∃ z, Same x (symmetric m z) := by
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ x, LeastFixed k A.c a x := by
    filter_upwards [tiny_eventually] with a ha
    obtain ⟨x,hx⟩ := attained_for (k:=k) A.hc (by omega) ha
    exact ⟨x,(least_iff_solution A.hc (by omega) ha).2 hx⟩
  apply uniform_selection hp
  intro u hu
  obtain ⟨m,z,hm,_,he,_⟩ := project_one A hk u
    ((hu.and tiny_eventually).mono fun _ v => (least_iff_solution A.hc (by omega) v.2).1 v.1)
  subst m
  filter_upwards [he] with a h using ⟨h.1,h.2.1,z a,h.2.2⟩



/-- The measure used for the breakpoint in Section 12. -/
def splitMass (q : ℝ) (x : Box forest) :=
  Replica.unit.real {t | pair x t < q/2}

lemma splitMass_eq (A : Heat.Reference k) (hx : x ∈ domain) :
    splitMass A.q x = (A.mark (pair x)).val := by
  let m := A.mark (pair x)
  have he : ∀ᵐ t ∂volume, t ≠ m.val := ae_iff.mpr (by simp)
  have h : {t | pair x t < A.q/2} =ᵐ[Replica.unit] Ioc 0 m.val := by
    filter_upwards [ae_restrict_of_ae (s:=Ioc (0:ℝ) 1) he,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
      with t hne ht
    constructor
    · exact fun h => ⟨ht.1,le_csSup ⟨1,Heat.low_up A.q (pair x)⟩ (Or.inr ⟨ht,h⟩)⟩
    intro ht'
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup (Heat.low_nn A.q (pair x)) (ht'.2.lt_of_ne hne)
    rcases hu with (rfl|hu)
    · exact (not_lt_of_ge ht.1.le hu').elim
    exact (hx.2.1.mono hu'.le).trans_lt hu.2
  unfold splitMass
  rw [measureReal_congr h,Replica.unit,measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc le_rfl m.property.2),
    Real.volume_real_Ioc,sub_zero,max_eq_left m.property.1]

/-- Lemma 12.1 and Proposition 12.3 for every selection of minimizers,
with the breakpoint given literally by Lebesgue measure. -/
theorem every_selection (A : Heat.Reference k) (hk : 2 ≤ k)
    (u : ℝ → Box forest) (hu : ∀ᶠ a in 𝓝[>] 0, LeastFixed k A.c a (u a)) :
    let m := fun a => splitMass A.q (u a)
    Tendsto m (𝓝[>] 0) (𝓝 A.m.val) ∧
    (∀ ε > (0:ℝ), ∀ᶠ a in 𝓝[>] 0, Near (u a) (m a) A.q ε) ∧
    ∃ z : ℝ → Directing,
      (∀ᶠ a in 𝓝[>] 0, m a ∈ Ioo (0:ℝ) 1 ∧
        Same (u a) (proj (forestCut (m a)) (m a) (u a)) ∧
        Same (u a) (symmetric (m a) (z a))) ∧
      ∀ j, 1 ≤ j → Tendsto (fun a => error (Tree.generate (z a)) (gaussianMoment A.m A.v) j)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hs := (hu.and tiny_eventually).mono fun _ v =>
    (least_iff_solution A.hc (by omega) v.2).1 v.1
  obtain ⟨_,z,rfl,ht,he,hj⟩ := project_one A hk u hs
  refine ⟨ht.congr' (hu.mono fun _ h => (splitMass_eq A h.1).symm),?_,z,?_,hj⟩
  · intro ε hε
    obtain ⟨δ,hd,_,hδ⟩ := localize A hk u hs
    filter_upwards [hu,hδ,hd.eventually (gt_mem_nhds hε)] with a h h' ha
    rw [splitMass_eq A h.1]
    exact h'.2.mono fun _ hv => hv.trans ha.le
  filter_upwards [he,hu] with a h h'
  rw [splitMass_eq A h'.1]
  exact h

end
end OddSpin.Layer
