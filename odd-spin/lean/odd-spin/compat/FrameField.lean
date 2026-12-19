-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FrameEdge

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

def newView (S : Frame L N) (u : Kind L → ℝ) (v : control L p) (F : Table κ p)
    (t : Tail L N) (a : Fin N → S.β) (e : κ) (i : Site N) : ℝ :=
  root (KernelTower.prod _ S.tower (hidden v))
    (fun j : Labels L (Site N) => prior j.1.1) (gridExponents L)
    (fun w => S.H a (pathFst _ w) + pay v (F e) (S.spinAt i (pathFst _ w)) (pathSnd _ w))
    (rootArray t.2.1 t.2.2)
    (fun j w => dictionaryFactor
      (fun l k x y => direction l (S.spinAt k x) y)
      (fun l k x y => anchor l (S.spinAt k x) y) u j (pathFst _ w))

def unaryGain (S : Frame L N) (u : Kind L → ℝ) (v : control L p) (F : Table κ p)
    (t : Tail L N) (a : Fin N → S.β) :=
  coinMean (fun e => FiniteLaw.uniform.expect (newView S u v F t a e)) - view S u t (S.H a)

lemma added_int (M : Family) (hv : Supported M) (hn : 0 < N) (u : Kind L → ℝ)
    (v : control L p) (F : Table κ p) :
    Integrable (added M u v F) ((P M L N).prod (siteLaw N)) := by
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
  rw [funext (added_code M hv hn u v F)]
  exact Integrable.of_bound (hg.measurable.comp hk).aestronglyMeasurable _
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (meanVal_facts L F hb).2 _)

lemma unary_pointwise (s : (L N : ℕ) → Frame L N) (u : Kind L → ℝ)
    (v : control L p) (F : Table κ p) (z : Roots L N) :
    (∫ i, added (embedFrame s) u v F (z,i) ∂siteLaw N) =
    unaryGain (s L N) u v F z.2 (labels N z.1) := by
  let g := newView (s L N) u v F z.2 (labels N z.1)
  let d := view (s L N) u z.2 ((s L N).H (labels N z.1))
  have ee (h : Site N → ℝ) : (∫ i, h i ∂siteLaw N) = FiniteLaw.uniform.expect h := by
    rw [integral_siteLaw,FiniteLaw.expect_uniform]
    simp [Site]
  rw [ee]
  change FiniteLaw.uniform.expect (fun i => FiniteLaw.uniform.expect (fun e => g e i) - d) =
    FiniteLaw.uniform.expect (fun e => FiniteLaw.uniform.expect (g e)) - d
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,← FiniteLaw.expect_comm _ _ g]

theorem unary_step (s : (L N : ℕ) → Frame L N) (L N : ℕ) (hn : 0 < N)
    (u : Kind L → ℝ) (v : control L p) (F : Table κ p) :
    (∫ z, added (embedFrame s) u v F z ∂(P (embedFrame s) L N).prod (siteLaw N)) =
    stepAvg (s L N) (unaryGain (s L N) u v F) := by
  have hi := added_int (embedFrame s) (embed_supported s) hn u v F
  have hg := hi.integral_prod_left
  rw [integral_prod _ hi]
  simp_rw [unary_pointwise] at hg ⊢
  exact embed_integral s _ hg

theorem select (S : Frame L N) {C D ε : ℝ} {F : Table κ p} (h : MoveProperty L N C D F ε)
    (hc : Stable S C) (hn : 0 < N) {u : Kind L → ℝ} (hu : Room S u D)
    (q : Hierarchy (L+1)) :
    ∃ v, stepAvg S (physicalGain S u F) - edge F q <
      (p+1:ℝ)*(stepAvg S (unaryGain S u v F) - field F q v) + ε := by
  have hc' : Stable (place S L N) C := by rw [place_self]; exact hc
  have hu' : Room (place S L N) u D := by rw [place_self]; exact hu
  obtain ⟨v,hv⟩ := h.actual _ (embed_supported (place S)) (embed_ctrl _ hc') hn u
    (room_near _ hu') q
  rw [physical_step,unary_step _ L N hn,place_self] at hv
  exact ⟨v,hv⟩

#print axioms select

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
