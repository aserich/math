module
public import OddSpin.WeakMeasure
public import OddSpin.PartTwo
public import OddSpin.AllMinima

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # The last assertion of Theorem 2 for an arbitrary minimizer

There may be several minimizing laws. The one in the hypothesis
need not be the one that the finite-graph comparison produces.
-/
open Moment
variable {X : Literal.Mark} {x y : Box forest} {m a b η κ : ℝ} {p : ℕ}

lemma HasOneStepLaw.unique (h : HasOneStepLaw x m X) (h' : HasOneStepLaw y m X)
    (hx : x ∈ domain) (hy : y ∈ domain) : Same x y := by
  apply raw_same hx.1 hy.1
  intro i
  filter_upwards [h i,h' i] with T ht ht' using ht.trans ht'.symm

lemma diagonal (hp : 2 ≤ p) (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1)
    (hs : ConditionallySymmetric X) (hx : x ∈ domain) (h : HasOneStepLaw x m X) :
    game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = J (X.one hm) p b a := by
  obtain ⟨hl,he⟩ := faithful hs hm ha p b
  rw [he]
  obtain _|k := p
  · omega
  rw [Nat.add_sub_cancel]
  exact evaluate_same ha hm (by omega) rfl hx (h.unique hl hx (sym_mem hm _))

theorem pressure_of_minimizer (hp : 2 ≤ p) (hb : 0 < b) (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1)
    (hs : ConditionallySymmetric X) (h : HasOneStepLaw x m X) (hx : LeastFixed (p-1) (p*b^2) a x) :
    Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 (J (X.one hm) p b a)) := by
  obtain ⟨y,hy,hg⟩ := Statement.cavity_pressure p hp hb ha
  have he := le_antisymm (hy.2.2 x hx.1 hx.2.1) (hx.2.2 y hy.1 hy.2.1)
  rwa [he,diagonal hp ha hm hs hx.1 h] at hg

/-- Among all cavity fixed points, it suffices to find *one*
minimizer with the indicated conditional Gram lower bound. -/
theorem conditional_pressure_gap (hp : Odd p) (h₃ : 3 ≤ p) (hb : 0 < b)
    (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1), η ≤ m → m ≤ 1-η →
      ∀ X : Literal.Mark, ConditionallySymmetric X → η ≤ volume.real (good X.base κ) →
      ∀ x, HasOneStepLaw x m X → LeastFixed (p-1) (p*b^2) a x →
        Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 (J (X.one hm) p b a)) ∧
        unrestricted p b a < J (X.one hm) p b a := by
  obtain ⟨_,_,_,_,ht⟩ := conditional_separation hp h₃ hb hη hκ
  filter_upwards [ht,tiny_eventually] with a ht' ha
  intro m hm hlo hhi X hs hg x hx hf
  obtain ⟨Y,_,hle,hlt⟩ := ht' m hm hlo hhi X hs hg
  exact ⟨pressure_of_minimizer (by omega) hb ha hm hs hx hf,hle.trans_lt hlt⟩


end
end OddSpin.Literal
