module
public import Bethe.Atoms

@[expose] public section
namespace Bethe.CM.Empirical
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {C : ℕ → Config} {W c : ℝ} {D : Data W} [D.Positive] (h : Empirical C D)
    (K : Fields D) (P : Paint) (r : ℕ)


include h

theorem moments (hc : 0 < c) (i : ℕ) (d : Bool) :
    Tendsto (fun n => ∫ ω, moment d ((C n).density hc P r i ω) ∂(C n).law K)
      atTop (𝓝 (moment d (atom D.limitTree P r i))) := by
  let T := D.limitTree
  let S := {v | T.code P r v = i}
  have hs : MeasurableSet S := measurableSet_eq_fun (T.mcode P r) measurable_const
  let L := fun n => two d ((C n).seeing (W:=W) hc P r i)
  have he (A : Pattern (r+1)) (y : Env W) (hy : y ∈ A.cylinder P W) (n) z
      (hz : z ∈ A.occurs P (C n) W) :
      y ∈ Env.view D ⁻¹' duo d S ↔ z ∈ L n := by
    have hu (b) := (Pattern.agrees D hc hy hz (Nat.lt_succ_self r) b).2
    change (T.code P r (Env.view D y false) = i ∧ (d = true → T.code P r (Env.view D y true) = i)) ↔
      ((C n).see hc P r (z.2 false) z.1 = i ∧ (d = true → (C n).see hc P r (z.2 true) z.1 = i))
    rw [hu false,hu true]
  have h₀ := h.probabilities K P (r+1) (L:=L) ((Env.views D).measurable (duo_meas d hs))
    (fun n => two_meas d ((C n).seeing_meas hc P r i)) he
  rw [(Env.views D).measureReal_preimage (duo_meas d hs).nullMeasurableSet,duo_prob d hs] at h₀
  exact h₀.congr' (Eventually.of_forall fun n => two_prob d ((C n).seeing_meas hc P r i))

include P in
theorem acyclic (hc : 0 < c) :
    Tendsto (fun n => ∫ ω, (C n).cycleFraction r ω ∂(C n).law K) atTop (𝓝 0) := by
  let L := fun n => two false ((C n).cyclic (W:=W) r)
  have he (A : Pattern (r+1)) (y : Env W) (hy : y ∈ A.cylinder P W) (n) z
      (hz : z ∈ A.occurs P (C n) W) : y ∈ (∅ : Set (Env W)) ↔ z ∈ L n :=
    iff_of_false (Set.notMem_empty _) (fun hh =>
      (Pattern.agrees D hc hy hz (Nat.lt_succ_self r) false).1 hh.1)
  have h₀ := h.probabilities K P (r+1) (L:=L) MeasurableSet.empty
    (fun n => two_meas false ((C n).cyclic_meas r)) he
  rw [measureReal_empty] at h₀
  exact h₀.congr' (Eventually.of_forall fun n => two_prob false ((C n).cyclic_meas r))

end
end Bethe.CM.Empirical
