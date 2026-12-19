-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Trajectory

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


def leaf {Ω : Type} : (L : ℕ) → FinitePath Ω (L+1) → Ω
  | 0,y => y.1
  | L+1,y => leaf L y.2

lemma empty_mean {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (L : ℕ) (m : Fin (L+1) → ℝ) (hm : ∀ i, 0 < m i) (hl : m (Fin.last L) = 1)
    (H : Ω → ℝ) :
    backwardLog _ (emptyTower Ω (L+1)) m (fun w => H (leaf L w)) =
      Real.log (FiniteLaw.uniform.expect (fun a => Real.exp (H a))) := by
  induction L with
  | zero =>
    change FiniteLaw.uniform.logMean (m 0) H = _
    rw [show m 0 = 1 from hl]
    simp [FiniteLaw.logMean,FiniteLaw.expMoment]
  | succ L ih =>
    change FiniteLaw.uniform.logMean (m 0)
      (fun _ : Ω => backwardLog _ (emptyTower Ω (L+1)) (fun j => m j.succ)
        (fun w => H (leaf L w))) = _
    rw [FiniteLaw.logMean_const _ (hm 0).ne']
    exact ih _ (fun j => hm j.succ) hl

abbrev Config (N : ℕ) := Site N → Spin

lemma full_read (L N : ℕ) (i : Site N) :
    Both L (emptyTower (Config N) (L+1)) (fun w => leaf L w i) := by
  induction L with
  | zero =>
    have hu (z : Config N) : 0 < FiniteLaw.uniform.weight z := by
      unfold FiniteLaw.uniform
      dsimp only
      positivity
    exact ⟨⟨fun _ => false,hu _,by change spin false < 1; norm_num [spin]⟩,
      ⟨fun _ => true,hu _,by change -1 < spin true; norm_num [spin]⟩⟩
  | succ L ih => exact fun _ => ih

def bare (L N b p : ℕ) : State κ L N b p where
  Ω := Config N
  T := emptyTower (Config N) (L+1)
  V i w := leaf L w i
  H _ _ := 0
  sees := full_read L N

omit [Fintype κ] [Nonempty κ] in
lemma unfilled (L N b p : ℕ) (B : ℝ) : Loose (bare (κ := κ) L N b p) Finset.univ B := by
  refine ⟨fun _ _ _ _ => rfl,fun _ j _ _ => ?_⟩
  simp [bare,univ_debit]

def tableCost (F : Table κ p) (d : Draw κ N p) (σ : Config N) :=
  if d.real then F d.sign (fun j => σ (d.edge j)) else 0

def logGraph (F : Table κ p) (z : Supply κ N b p) :=
  Real.log (FiniteLaw.uniform.expect fun σ : Config N =>
    Real.exp (∑ i : Cell N b, tableCost F (fetch z i) σ))

/-- Extensive normalized pressure. N independent blocks of b slots each.
Every slot has independent Bernoulli activation, a uniform disorder label
and p+1 independent uniform sites. -/
def graph (R : Rate p) (F : Table κ p) (N b : ℕ) :=
  (iid N b (drawLaw R N)).expect (logGraph F)

lemma physical_endpoint (R : Rate p) (F : Table κ p) (L N b : ℕ) :
    plain ((equip (bare L N b p) Finset.univ F).frame R) = graph R F N b := by
  apply FiniteLaw.expect_congr
  intro z
  have he := empty_mean L (gridExponents L) (gridExponents_pos L) (gridExponents_last L)
    (fun σ => ∑ i : Cell N b, tableCost F (fetch z i) σ)
  dsimp only [State.frame,equip,bare]
  simp only [zero_add]
  exact he

theorem finite_upper (R : Rate p) (F : Table κ p) {B ε : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hn : 0 < N)
    (h : MoveProperty L N (2*B*b) (2*B) F ε) (q : Hierarchy (L+1)) :
    ∃ xs : Pathway L N b p, Fits Finset.univ xs ∧
      graph R F N b ≤ plain ((play F (bare L N b p) xs).frame R) -
        R.u * charge F q xs + (N:ℝ)*b * (R.r*edge F q) +
        (N:ℝ)*b * (R.r*ε) + 3*scoreScale N := by
  obtain ⟨xs,hx,hu⟩ := replace_all R F hb hf hn h q _ _ (unfilled L N b p B)
  refine ⟨xs,hx,?_⟩
  have hl := (optimum_error ((equip (bare L N b p) Finset.univ F).frame R)).1
  rw [physical_endpoint] at hl
  have hr := (optimum_error ((play F (bare L N b p) xs).frame R)).2
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at hu
  linarith

#print axioms finite_upper

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
