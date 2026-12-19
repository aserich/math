-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import CountMismatch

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

variable {p b L N : ℕ}

lemma Counts.Regular.lip_samp {α : Type} [Fintype α] {B : ℝ} {G : List α → ℝ}
    (h : Regular G B) (P : FiniteLaw α) (k l : ℕ) :
    |sampling P k G - sampling P l G| ≤ B * |(k:ℝ)-l| := by
  apply nat_lipschitz_of_step (f := fun m => sampling P m G) h.pos _ k l
  intro n
  rw [sampling,← P.expect_const (sampling P n G),← FiniteLaw.expect_sub]
  refine FiniteLaw.abs_expect_le _ ?_
  intro a
  rw [← samp_sub]
  exact samp_bound _ _ (fun ys _ => h.cost a ys)

/-- Extensive Poisson pressure with the product of uniform probability
measures as reference. Empty spin sets are used only outside N ≥ 1. -/
def poissonGraph (d : ℝ≥0) (F : Table κ p) (N : ℕ) :=
  randomLength (d*N) (bondLaw N p) (pressureList F)

lemma poisson_graph_bound (R : Rate p) (F : Table κ p) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (N b : ℕ) :
    |poissonGraph (density R b) F N - graph R F N b| ≤ 2*B*√((density R b:ℝ)*N) := by
  rw [graph_bin]
  have hm : ((density R b * N:ℝ≥0):ℝ) = (N*b:ℕ)*R.r := by
    rw [NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_mul]
    change R.r * b * N = _
    ring
  have he := bin_poisson _ R.positive.le R.r_le _ hm _ hb ((pressure_regular N F hb hf).lip_samp
    (bondLaw N p))
  rw [NNReal.coe_mul,NNReal.coe_natCast] at he
  exact he

theorem finite_poisson_game (R : Rate p) (F : Table κ p) {B ε : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hn : 0 < N) (hm : 0 < b)
    (h : MoveProperty L N (2*B*b) (2*B) F ε) (q : Hierarchy (L+1)) :
    ∃ M : Menu L p, poissonGraph (density R b) F N ≤
      (N:ℝ) * (game (density R b) F q M + (density R b:ℝ)*ε) +
      3*scoreScale N + 2*B*b*R.u^2 + 2*B*√((density R b:ℝ)*N) := by
  obtain ⟨M,he⟩ := finite_game R F hb hf hn hm h q
  exact ⟨M,by linarith [(abs_le.mp (poisson_graph_bound R F hb hf N b)).2]⟩

#print axioms finite_poisson_game

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
