module
public import Bethe.RegularTree
public import Bethe.RegularJump

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


variable {T : Tree} {n : ℕ}

def Homogeneous (T : Tree) (n : ℕ) (w : ℝ) :=
  ∀ᵐ v ∂T.μ, T.degree v = n ∧ T.b v = 0 ∧ ∀ i ∈ T.ports v, T.w v i = w

theorem canonical (hw : 0 ≤ w) (n : ℕ) : Homogeneous (tree n hw) n w :=
  Eventually.of_forall (fun _ => ⟨card_range _,rfl,fun _ _ => rfl⟩)

theorem Homogeneous.code (h : Homogeneous T n w) (hw : 0 ≤ w) (P : Paint) (r : ℕ) :
    ∀ᵐ v ∂T.μ, T.code P r v = (tree n hw).code P r () := by
  induction r with
  | zero =>
    filter_upwards [h] with v hv
    erw [Tree.code,Tree.code,hv.1,hv.2.1]
    change number (P.mark 0,n) = number (P.mark 0,(range n).card)
    rw [card_range]
  | succ r ih =>
    filter_upwards [h,ih,T.ae_move ih] with v hv he hm
    erw [Tree.code_step]
    have hn : Fintype.card ↥(T.ports v) = Fintype.card ↥((tree n hw).ports ()) := by
      rw [Fintype.card_coe,Fintype.card_coe]
      exact hv.1.trans (card_range _).symm
    refine ⟨he,Fintype.equivOfCardEq hn,fun i => ?_⟩
    exact ⟨congrArg P.mark (hv.2.2 i.val i.property),hm i.val i.property⟩

theorem Homogeneous.same (h : Homogeneous T n w) (hw : 0 ≤ w) :
    T.Same (tree n hw) := by
  intro P r f _
  unfold Tree.test
  have he : (∫ v, f (T.code P r v) ∂T.μ) = ∫ _ : T.V, f ((tree n hw).code P r ()) ∂T.μ :=
    integral_congr_ae ((h.code hw P r).mono fun v hv => congrArg f hv)
  rw [he,integral_const,probReal_univ,one_smul]
  have hu : (fun v => f ((tree n hw).code P r v)) =
      (fun _ : (tree n hw).V => f ((tree n hw).code P r ())) := by
    funext v;rw [show v = () from Subsingleton.elim (α:=Unit) _ _]
  rw [hu,integral_const,probReal_univ,one_smul]

theorem normalized (hn : 2 ≤ n) (hc : 0 < c) (hw : 0 ≤ w) :
    (tree n hw).bethe c + n/2*log (1+w) = value n c w := by
  have hd : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  apply le_antisymm
  · obtain ⟨v,hv,he,hb⟩ := opt_trial hn hc hw
    rw [hb,phi_fixed hc hw he]
    exact below_value hd hc hw hv
  obtain ⟨v,hv⟩ := opt_exists hd hc hw
  rw [hv.value_eq,← phi_fixed hc hw (hv.fixed hd hc hw)]
  exact add_le_add (score_bound hc hw n (spin_allowed hc
    (mul_nonneg (Nat.cast_nonneg _) hv.1))) le_rfl

/-- Scalar formula for every regular tree law, also with auxiliary
marks. The coordinate in the display is the original log message u. -/
theorem regular_formula (hn : 2 ≤ n) (hc : 0 < c) (hw : 0 ≤ w)
    (h : Homogeneous T n w) :
    IsGreatest ((fun u => Phi n c w (exp u)) '' Set.Ici 0)
      (T.bethe c + n/2*log (1+w)) := by
  rw [(h.same hw).bethe c,normalized hn hc hw]
  exact scalar_maximum (by exact_mod_cast (show 1 < n from hn)) hc hw

theorem regular_line (hc : 0 < c) (hw : 0 ≤ w) (h : Homogeneous T 2 w) :
    T.bethe c + log (1+w) = log (1+c+w) := by
  rw [(h.same hw).bethe c]
  simpa using (normalized (n:=2) le_rfl hc hw).trans (by
    norm_num;exact line hc hw)

end
end Bethe.Regular
