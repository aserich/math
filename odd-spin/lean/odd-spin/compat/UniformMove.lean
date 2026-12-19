-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import RootField

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


/-- The hierarchy, the energies, and the distributions can be chosen
independently for each size and grid. -/
def diagonal (s : ℕ → ℕ → Family) : Family where
  Ω L N := (s L N).Ω L N
  finite L N := (s L N).finite L N
  tower L N := (s L N).tower L N
  read L N := (s L N).read L N
  law L N := (s L N).law L N
  prob L N := (s L N).prob L N
  labels L N := (s L N).labels L N
  iid L N := (s L N).iid L N
  rate L N := (s L N).rate L N
  logWeight L N := (s L N).logWeight L N
  measurable L N := (s L N).measurable L N

lemma diag_ctrl {s : ℕ → ℕ → Family} {L N : ℕ} {C : ℝ} (h : Controlled (s L N) L N C) :
    Controlled (diagonal s) L N C :=
  ⟨h.nonneg,h.density,h.bound,h.change,h.add,h.field⟩

variable {p : ℕ}

def MoveProperty (L N : ℕ) (C D : ℝ) (F : Table κ p) (ε : ℝ) : Prop :=
  ∀ M, Supported M → Controlled M L N C → ∀ u, AlmostMax M L N u D →
    AllowsMove M L N u F ε

theorem uniform_move (M₀ : Family) (hv : Supported M₀)
    {C D ε : ℝ} (hc : ∀ L N, Controlled M₀ L N C) (hD : 0 ≤ D)
    (F : Table κ p) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop, MoveProperty L (n+1) C D F ε := by
  classical
  have pick (L N : ℕ) :
      ∃ (M : Family) (u : Kind L → ℝ), Supported M ∧ Controlled M L N C ∧
        AlmostMax M L N u D ∧ (AllowsMove M L N u F ε → MoveProperty L N C D F ε) := by
    by_cases h : MoveProperty L N C D F ε
    · obtain ⟨u,hu⟩ := exists_maximum M₀ L N (hc L N)
      refine ⟨M₀,u,hv,hc L N,⟨hu.1,fun v h' => ?_⟩,fun _ => h⟩
      exact le_add_of_le_of_nonneg (hu.2 h') (by positivity)
    · unfold MoveProperty at h
      push Not at h
      obtain ⟨M,hv',hc',u,hu,h⟩ := h
      exact ⟨M,u,hv',hc',hu,fun ha => (h ha).elim⟩
  choose s u h using pick
  have hs : Supported (diagonal s) := fun L N => (h L N).1 L N
  have hn : NearSequence (diagonal s) (fun _ n => n) (fun L n => u L (n+1)) :=
    fun L => ⟨C,D,Eventually.of_forall fun n => ⟨diag_ctrl (h L (n+1)).2.1,(h L (n+1)).2.2.1⟩⟩
  let B := ∑ t : κ × (Fin (p+1) → Spin), |F t.1 t.2|
  have hb : ∀ e a, |F e a| ≤ B := fun e a => Finset.single_le_sum
    (fun t _ => abs_nonneg (F t.1 t.2)) (Finset.mem_univ (e,a))
  have hb' : (0:ℝ) ≤ B := by unfold B; positivity
  have ht := near_direction (diagonal s) hs _ _ (fun _ => tendsto_id) hn
    (fun _ _ => F) hb' (fun _ _ => hb) he
  filter_upwards [ht] with L hL
  filter_upwards [hL] with n hh
  exact (h L (n+1)).2.2.2 hh

/-- In particular, the forward difference of an actual physical insertion
minus its trial cost is dominated by that of a legal unary insertion,
uniformly at all these approximate maxima. -/
lemma MoveProperty.actual {L N : ℕ} {C D ε : ℝ} {F : Table κ p}
    (h : MoveProperty L N C D F ε)
    (M : Family) (hv : Supported M) (hc : Controlled M L N C) (hn : 0 < N)
    (u : Kind L → ℝ) (hu : AlmostMax M L N u D) (q : Hierarchy (L+1)) :
    ∃ v, inserted M L N u F - edge F q <
      (p+1:ℝ)*((∫ z, added M u v F z ∂(P M L N).prod (siteLaw N)) - field F q v) + ε := by
  obtain ⟨v,hv'⟩ := h M hv hc u hu q
  exact ⟨v,by rw [integral_added M hv hn]; exact hv'⟩

#print axioms uniform_move
#print axioms MoveProperty.actual

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
