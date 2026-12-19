-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Letter
public import SecantContact

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


attribute [local instance] carrierMeasurable carrierBorel

variable {p L N : ℕ}

def appended (M : Family) (u : Kind L → ℝ) (z : Roots L N) (i : Site N)
    (v : control L p) (F : Table κ p) (e : κ) :=
  root (KernelTower.prod _ (M.tower L N) (hidden v))
    (fun j : Labels L (Site N) => prior j.1.1) (gridExponents L)
    (fun w => base M L N z.1 z.2.1.1 z.2.1.2 (pathFst _ w) +
      pay v (F e) (M.read L N i (pathFst _ w)) (pathSnd _ w))
    (rootArray z.2.2.1 z.2.2.2)
    (fun j w => dictionaryFactor (probe M direction N) (probe M anchor N) u j (pathFst _ w))

def added (M : Family) (u : Kind L → ℝ) (v : control L p) (F : Table κ p)
    (z : Roots L N × Site N) : ℝ :=
  coinMean (appended M u z.1 z.2 v F) -
    sample M L N u z.1

def siteCode (M : Family) (u : Kind L → ℝ) (z : Roots L N × Site N) : Hierarchy L :=
  rootEncoding (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1)
    (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (fun y i => spin (read M N L y i)) z.1 z.2

omit [Fintype κ] [Nonempty κ] in
lemma code_appended (M : Family) (hv : Supported M) (hn : 0 < N) (u : Kind L → ℝ)
    (z : Roots L N × Site N) (v : control L p) (F : Table κ p) (e : κ) :
    appended M u z.1 z.2 v F e - sample M L N u z.1 =
      edgeVal L F e (join v.1 (siteCode M u z) v.2.val) :=
  unary_expansion (rootArray z.1.2.2.1 z.1.2.2.2) (M.tower L N)
    (fun i : Labels L (Site N) => prior i.1.1)
    (base M L N z.1.1 z.1.2.1.1 z.1.2.1.2)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    _ (hv L N hn z.2) v F e

lemma added_code (M : Family) (hv : Supported M) (hn : 0 < N) (u : Kind L → ℝ)
    (v : control L p) (F : Table κ p) (z : Roots L N × Site N) :
    added M u v F z = meanVal L F (join v.1 (siteCode M u z) v.2.val) := by
  unfold added meanVal coinMean
  simp_rw [← code_appended M hv hn]
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const]

theorem integral_added (M : Family) (hv : Supported M) (hn : 0 < N) (u : Kind L → ℝ)
    (v : control L p) (F : Table κ p) :
    (∫ z, added M u v F z ∂(P M L N).prod (siteLaw N)) =
      field F (trial M N L u) v := by
  let k := siteCode (N := N) M u
  have hk : Measurable k := measurable_rootEncoding_joint (M.tower L N)
    (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (fun y i => spin (read M N L y i)) (measurable_base M L N)
  have hb : ∀ e s, |F e s| ≤ ∑ t : κ × (Fin (p+1) → Spin), |F t.1 t.2| := fun e s =>
    Finset.single_le_sum (fun t _ => abs_nonneg (F t.1 t.2)) (Finset.mem_univ (e,s))
  let G := fun z => meanVal L F (join v.1 z v.2.val)
  have hg : Continuous G :=
    (meanVal_facts L F hb).1.comp (Continuous.finInsertNth (A := fun _ => Hierarchy L)
      v.1 continuous_id continuous_const)
  change _ = ∫ z, G z ∂Measure.map k ((P M L N).prod (siteLaw N))
  rw [integral_map hk.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (added_code M hv hn u v F))

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
