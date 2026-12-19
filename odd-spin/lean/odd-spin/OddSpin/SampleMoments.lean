module
public import OddSpin.ConditionalSeparation

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # A one-step mark and all its tree coordinates
Condition on one quenched uniform. Each cell of the cut partition
draws an independent second uniform. Within that cell, all paths
observe exactly the same magnetization. -/

variable {X : Literal.Mark} {z : Directing}

def childMoment (X : Literal.Mark) (u : U) (n : ℕ) := ∫ s, (X.spin u s)^n

def HasOneStepLaw (x : Moment.Box forest) (m : ℝ) (X : Literal.Mark) :=
  ∀ i, ∀ᵐ T ∂law (degree i), Tree.raw x (degree i) T =
    ∫ u, ∏ A ∈ parts T m (Finset.range (degree i)), childMoment X u A.card

lemma Samples.power (R : Samples X.base (Tree.generate z) 0) (u : U) (n : ℕ) :
    childMoment X u n = signedMoment (R.root u) n := by
  have hh := R.law_leaf u (fun x => x^n) (by fun_prop)
    ⟨1,fun x hx => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx⟩
  apply hh.trans
  rw [signedMoment]
  split
  · next he =>
    simp only [Tilt.zero_bias,he.neg_pow,mix_const]
    obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp he
    exact generate_mom z j (R.root u)
  next he =>
    simp only [Tilt.zero_bias,(Nat.not_even_iff_odd.mp he).neg_pow,mix,add_zero,sub_zero,one_mul,add_neg_cancel,zero_div,
      integral_zero]

lemma Samples.hasLaw (R : Samples X.base (Tree.generate z) 0) {m : ℝ} (hm : m ≤ 1) :
    HasOneStepLaw (symmetric m z) m X := by
  intro i
  filter_upwards [read_sym hm z i] with T ht
  have hs (n : ℕ) : Measurable (fun y => signedMoment y n) := by
    by_cases h : Even n
    · simpa only [signedMoment,ite_eq_left h] using (scalar_cont n).measurable
    simp only [signedMoment,ite_eq_right h]; exact measurable_const
  have hm' : Measurable (fun y => treeProduct m (signedMoment y) (degree i) T) :=
    Finset.measurable_prod _ fun _ _ => hs _
  rw [ht]
  have hr : Measure.map R.root volume = z.toMeasure := R.law_root.map_eq
  rw [←hr,integral_map R.law_root.measurable.aemeasurable hm'.aestronglyMeasurable]
  simp only [R.power,treeProduct]

lemma Samples.moment_error (R : Samples X.base (Tree.generate z) 0)
    (l : ℕ → ℝ) (j : ℕ) :
    OneStep.error X.base l j = OneStep.error (Tree.generate z) l j := by
  have he (u : U) : OneStep.mom X.base j u =
      OneStep.mom (Tree.generate z) j (R.root u) := by
    rw [generate_mom]
    exact (R.power u (2*j)).trans (ite_eq_left (even_two_mul j))
  have hr : Measure.map R.root X.base.outer = (Tree.generate z).outer := R.law_root.map_eq
  rw [OneStep.error,OneStep.error,←hr,
    integral_map R.law_root.measurable.aemeasurable (by fun_prop)]
  simp_rw [he]


end
end OddSpin.Literal
