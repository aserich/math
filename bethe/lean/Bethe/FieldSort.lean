module
public import Bethe.Uniqueness
public import Mathlib.Analysis.Calculus.Monotone

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


/-- Pointwise order of arbitrary maximizing branches at distinct fields. -/
theorem On.prefers (hx : T.On c t x) (hy : T.Trial c y) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) (ht : 0 ≤ t) :
    T.value c y + t*T.rootMean y ≤ T.value c x + t*T.rootMean x := by
  rw [← hy.field_value hc hW hf ht,← hx.trial.field_value hc hW hf ht,
    ((on_iff ht).mp hx).value hc (T.field_bounded hW ht) hf]
  have hw := T.field_bounded hW ht
  exact (((hy.field ht).achieves_iff hc hw hf).mpr le_rfl).le (hy.field ht) hc hw

theorem On.sorted (hx : T.On c t x) (hy : T.On c s y) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) (ht : 0 ≤ t) (hs : t < s) : x ≤ᵐ[T.μ] y := by
  have ha := hx.trial.maximum hy.trial
  have hb := hx.trial.minimum hy.trial
  have hm : T.rootMean (x ⊔ y) + T.rootMean (x ⊓ y) = T.rootMean x + T.rootMean y := by
    unfold rootMean
    rw [← integral_add (ha.integrable hc) (hb.integrable hc),
      ← integral_add (hx.trial.integrable hc) (hy.trial.integrable hc)]
    exact integral_congr_ae (Eventually.of_forall fun v => max_add_min _ _)
  have he := hx.prefers hb hc hW hf ht
  have hu := hy.prefers ha hc hW hf (ht.trans hs.le)
  have hm' : T.rootMean (x ⊔ y) ≤ T.rootMean y := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    linarith only [he,hu,congrArg (t * ·) hm,hx.trial.sort hy.trial hc hW hf]
  have hxy := ae_eq_of_order (hy.trial.integrable hc) (ha.integrable hc)
    (Eventually.of_forall (show y ≤ x ⊔ y from le_sup_right)) hm'
  exact hxy.mono fun v he => (le_sup_left (a:=x v) (b:=y v)).trans_eq he.symm

theorem On.messages (hx : T.On c t x) (hy : T.On c s y) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) (ht : 0 ≤ t) (hs : t < s) :
    T.Below (T.msg c x) (T.msg c y) := by
  have hu := ht.trans hs.le
  have ha := ((on_iff ht).mp hx).bp hc (T.field_bounded hW ht) hf
  have hb := ((on_iff hu).mp hy).bp hc (T.field_bounded hW hu) hf
  refine Solves.ordered (T:=T) (a:=fun v => T.b v+t) (b:=fun v => T.b v+s)
    ⟨ha.solved.meas,ha.solved.eqn⟩ ⟨hb.solved.meas,hb.solved.eqn⟩ hc hW hf (Eventually.of_forall fun v => add_le_add_right hs.le _) ?_
  filter_upwards [hx.sorted hy hc hW hf ht hs,ha.root,hb.root] with v hv h₁ h₂
  exact (spin_strict hc).le_iff_le.mp (h₁.symm.trans_le (hv.trans_eq h₂))

end
end Bethe.Tree
