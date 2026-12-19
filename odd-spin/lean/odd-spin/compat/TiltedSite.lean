-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Splice

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p L : ℕ} {α β : Type} [Fintype α] [Fintype β]

def Firm (S : Point L) := Both L S.T S.V

lemma firm_zero (L : ℕ) : Firm (zeroPoint L) := by
  unfold Firm
  induction L with
  | zero =>
    have hh (e : Spin) : 0 < (FiniteLaw.uniform : FiniteLaw Spin).weight e := by
      unfold FiniteLaw.uniform; dsimp only; positivity
    exact ⟨⟨false,hh _,by change spin false < 1; norm_num [spin]⟩,
      ⟨true,hh _,by change -1 < spin true; norm_num [spin]⟩⟩
  | succ L ih => exact fun _ => ih

lemma both_prod (U : KernelTower β (L+1)) (T : KernelTower α (L+1))
    (V : FinitePath α (L+1) → Spin) (hV : Both L T V) :
    Both L (KernelTower.prod _ T U) (fun w => V (pathFst _ w)) := by
  induction L with
  | zero =>
    obtain ⟨b,hb⟩ := U.1.exists_weight_pos
    obtain ⟨⟨c,hc,hl⟩,⟨a,ha,hu⟩⟩ := hV
    exact ⟨⟨(c,b),mul_pos hc hb,hl⟩,⟨(a,b),mul_pos ha hb,hu⟩⟩
  | succ L ih =>
    exact fun z => ih (U.2 z.2) (T.2 z.1) (fun y => V (z.1,y)) (hV z.1)

lemma Firm.act {S : Point L} (h : Firm S) (x : Block (L+1)) : Firm (Fusion.act S x) :=
  both_prod x.T S.T S.V h

lemma both_plain (T : KernelTower α (L+1)) (V : FinitePath α (L+1) → Spin)
    (hV : Both L T V) (m : Fin (L+1) → ℝ) (H : FinitePath α (L+1) → ℝ) :
    TerminalInterior L (tilt _ T m H) (fun w => spin (V w)) := by
  induction L with
  | zero =>
    obtain ⟨⟨c,hc,hl⟩,⟨a,ha,hu⟩⟩ := hV
    exact FiniteLaw.spinMean_interior (T.1.tilt (m 0) (fun x => H (x,())))
      (fun x => spin (V (x,()))) (fun _ => (abs_spin _).le)
      ⟨c,T.1.tilt_weight_pos _ _ _ hc,hl⟩ ⟨a,T.1.tilt_weight_pos _ _ _ ha,hu⟩
  | succ L ih =>
    exact fun z => ih (T.2 z) (fun y => V (z,y)) (hV z) (fun j => m j.succ) (fun y => H (z,y))

def seeing {S : Point L} (h : Firm S) : Source L where
  α := S.Ω
  T := tilt _ S.T (gridExponents L) S.H
  V := S.V
  inside := both_plain S.T S.V h _ _

lemma act_gain (S : Point L) (x : Block (L+1)) :
    value (act S x) - value S = backwardLog _
      (KernelTower.prod _ (tilt _ S.T (gridExponents L) S.H) x.T) (gridExponents L)
      (fun z => x.A (pathSnd _ z) (S.V (pathFst _ z))) := by
  rw [← tilt_prod_fst,← KernelTower.insertion,backwardLog_prod_fst]
  rfl

omit [Fintype κ] [Nonempty κ] in
lemma feed_exact {S : Point L} (h : Firm S) (v : control L p) (F : Table κ p) (e : κ) :
    value (feed S F (v,e)) - value S =
    edgeVal L F e (join v.1 (code (seeing h)) v.2.val) := by
  refine (act_gain S (atom F (v,e))).trans ?_
  have he := unary_realize (emptyLetter v) v.1 (F e) L (seeing h).T
    S.V (present v).U (present v).D (gridExponents L) (gridExponents_pos L)
    (gridExponents_last L) (seeing h).inside
  simp only [(present v).code] at he
  exact he

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
