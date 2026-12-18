module
public import Bethe.IsingFactors

@[expose] public section
namespace Bethe.Ising
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {W : ℝ} {x : T.V → ℝ} {u m : T.V → ℕ → ℝ}

theorem sum_coupling (T : Tree) (v : T.V) :
    T.star (coupling T) v = T.star T.charge v / 2 := by
  simp only [coupling,J,Tree.star,Tree.charge,Finset.sum_div]

/-- At the root and over oriented edges we sum before averaging. -/
def Formula (T : Tree) (m : T.V → ℕ → ℝ) :=
  Integrable (vertex T m) T.μ ∧ Integrable (T.star (edge T m)) T.μ ∧
  T.bethe 1 + (∫ v, T.star (coupling T) v ∂T.μ)/2 - (∫ v, T.b v/2 ∂T.μ) =
    (∫ v, vertex T m v ∂T.μ) - (∫ v, T.star (edge T m) v ∂T.μ)/2

theorem formula_of_greatest (hW : T.Bounded W) (hf : T.FiniteMean) (hx : T.Greatest 1 x) :
    Formula T (convertMsg (T.msg 1 x)) := by
  let u := T.msg 1 x
  have hb : T.BP 1 x u := hx.bp one_pos hW
  have hz : T.value 1 x = T.bethe 1 := (hx.1.value one_pos hW hf).trans
    (Tree.bethe_eq one_pos hW).symm
  have h₁ := hb.root_integrable one_pos hW hf hx.1.1
  have h₂ := (hb.pair_in one_pos hW).integrable hf
  have h₃ := (Tree.charge_in hW).integrable hf
  have h₄ : Integrable (T.star (coupling T)) T.μ := by
    simp_rw [show T.star (coupling T) = fun v => T.star T.charge v/2 from funext (sum_coupling T)]
    exact h₃.div_const _
  have h₅ : Integrable (fun v => T.b v/2) T.μ :=
    (int_bound T.mb fun v => (abs_of_nonneg (T.hb v)).trans_le (hW.2.1 v)).div_const _
  have hs : Integrable (vertex T (convertMsg u)) T.μ := by
    refine ((h₁.sub h₄).sub h₅).congr (Eventually.of_forall fun v => ?_)
    change T.rootLog 1 u v - T.star (coupling T) v - T.b v/2 = _
    rw [root,add_sub_cancel_right,add_sub_cancel_right]
  have he : Integrable (T.star (edge T (convertMsg u))) T.μ := by
    refine (h₂.sub h₄).congr (Eventually.of_forall fun v => ?_)
    change T.star (T.pairTerm 1 u) v - T.star (coupling T) v = _
    rw [pair,add_sub_cancel_left]
  refine ⟨hs,he,?_⟩
  have eq := hb.evaluate one_pos hW hf hx.1.1
  rw [hz] at eq
  simp_rw [root,pair] at eq
  erw [integral_add (hs.add h₅) h₄,integral_add hs h₅,integral_add h₄ he] at eq
  have hj : (∫ v, T.star (coupling T) v ∂T.μ) = (∫ v, T.star T.charge v ∂T.μ)/2 := by
    simp_rw [sum_coupling,integral_div]
  unfold u at eq
  linarith only [eq,hj]

def Maximal (T : Tree) (m : T.V → ℕ → ℝ) :=
  Solution T m ∧ ∀ p, Solution T p → T.Below p m

theorem maximal_exists (hW : T.Bounded W) : ∃ m, Maximal T m := by
  obtain ⟨x,hx⟩ := Tree.greatest_exists one_pos hW
  exact ⟨_,largest hx hW⟩

theorem pressure (hW : T.Bounded W) (hf : T.FiniteMean) (hm : Maximal T m) :
    Formula T m := by
  obtain ⟨x,hx⟩ := Tree.greatest_exists one_pos hW
  let u := convertMsg (T.msg 1 x)
  have hu : Maximal T u := largest hx hW
  have ha : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i = m v i := by
    filter_upwards [hm.2 u hu.1,hu.2 m hm.1] with v hv hw i hi
    exact (hv i hi).antisymm (hw i hi)
  have hs : vertex T u =ᵐ[T.μ] vertex T m := by
    filter_upwards [T.ae_move ha] with v hv
    apply congrArg log
    apply sum_congr rfl
    intro a _
    apply congrArg (exp (T.b v / 2 * sign a) * ·)
    apply prod_congr rfl
    intro i hi
    unfold Tree.flip
    rw [hv i hi _ (T.incidence v i hi)]
  have he : T.star (edge T u) =ᵐ[T.μ] T.star (edge T m) := by
    filter_upwards [ha,T.ae_move ha] with v hn hv
    apply sum_congr rfl
    intro i hi
    unfold edge Tree.flip
    rw [hn i hi,hv i hi _ (T.incidence v i hi)]
  have h : Formula T u := formula_of_greatest hW hf hx
  refine ⟨h.1.congr hs,h.2.1.congr he,?_⟩
  rw [← integral_congr_ae hs,← integral_congr_ae he]
  exact h.2.2

end
end Bethe.Ising
