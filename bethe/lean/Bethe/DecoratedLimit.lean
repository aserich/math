module
public import Bethe.DecoratedLaw

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Ball
variable {T S : Tree} {x : T.V → ℝ} {y : S.V → ℝ} {P Q Q' : Paint}
  {a : T.V} {b : S.V} {r : ℕ} {c W t L : ℝ} {f : ℕ → ℝ}

variable {X : ℕ → T.V → ℝ} {Y : ℕ → S.V → ℝ} {D : ℕ → Paint}

theorem enriched_eventually
    (h : ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, (D n).mark (X n v) = Q.mark (x v)) (P : Paint) (r : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, (T.enriched P (D n) (X n)).node r v =
      (T.enriched P Q x).node r v := by
  induction r with
  | zero =>
    filter_upwards [h] with v hv
    filter_upwards [hv] with n hn
    simp [Ink.node,enriched,hn]
  | succ r ih =>
    filter_upwards [ih,T.ae_move ih] with v hv hw
    filter_upwards [hv,(eventually_all_finset _).mpr hw] with n hn he
    exact Ink.step.mpr ⟨hn,Equiv.refl _,fun i => ⟨rfl,he i.val i.property⟩⟩

theorem joint_limit (hX : ∀ n, Measurable (X n))
    (h : ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, (D n).mark (X n v) = Q.mark (x v))
    (P : Paint) (r : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    Tendsto (fun n => T.jointTest P (D n) (X n) r f) atTop (𝓝 (T.jointTest P Q x r f)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=T.μ)
    (F:=fun n v => f ((T.enriched P (D n) (X n)).node r v)) (fun _ => 1)
    (fun n => (meas_discrete f ((enriched_m P (D n) (hX n)).node r)).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact hf _)
    ?_
  filter_upwards [enriched_eventually h P r] with v hv
  exact tendsto_const_nhds.congr' (hv.mono (fun _ he => congrArg f he.symm))

theorem JointAt.limits (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (h : ∀ n, T.JointAt S (X n) (Y n) (D n))
    (hx : ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, (D n).mark (X n v) = Q.mark (x v))
    (hy : ∀ᵐ v ∂S.μ, ∀ᶠ n in atTop, (D n).mark (Y n v) = Q.mark (y v)) :
    T.JointAt S x y Q := by
  intro P r f hf
  exact tendsto_nhds_unique (joint_limit hX hx P r hf)
    ((joint_limit hY hy P r hf).congr' (Eventually.of_forall fun n => (h n P r f hf).symm))

theorem thresholds_ae {A : Finset ℝ} (hA : ∀ z ∈ A, z ∉ atoms T x)
    (hx : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v))) :
    ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, (thresholds A).mark (X n v) = (thresholds A).mark (x v) := by
  have he (z : ↥A) : ∀ᵐ v ∂T.μ, x v ≠ z.val := by
    have hz : T.μ {v | x v = z.val} = 0 := nonpos_iff_eq_zero.mp
      (le_of_not_gt (fun h => hA _ z.property h))
    simpa [ae_iff] using hz
  filter_upwards [hx,ae_all_iff.mpr he] with v hv hh
  have hp (z : ℝ) (hz : z ∈ A) : ∀ᶠ n in atTop, X n v < z ↔ x v < z := by
    rcases lt_or_gt_of_ne (hh ⟨z,hz⟩) with h|h
    · exact (hv.eventually (gt_mem_nhds h)).mono fun _ e => iff_of_true e h
    exact (hv.eventually (lt_mem_nhds h)).mono fun _ e =>
      iff_of_false (not_lt.mpr (le_of_lt e)) (not_lt.mpr (le_of_lt h))
  filter_upwards [(eventually_all_finset _).mpr hp] with n hn
  exact (same_thresholds A _ _).mpr hn

theorem JointLaw.limit (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (h : ∀ n, T.JointLaw S (X n) (Y n)) (mx : Measurable x) (my : Measurable y)
    (hx : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)))
    (hy : ∀ᵐ v ∂S.μ, Tendsto (fun n => Y n v) atTop (𝓝 (y v))) :
    T.JointLaw S x y := by
  intro Q
  have hQ := generates ((count_atoms T mx).union (count_atoms S my)) Q
  induction hQ with
  | cuts A ha =>
    exact JointAt.limits hX hY (D:=fun _ => thresholds A) (fun n => h n _)
      (thresholds_ae (fun z hz e => ha z hz (.inl e)) hx)
      (thresholds_ae (fun z hz e => ha z hz (.inr e)) hy)
  | coarser _ he ih => exact ih.coarser he
  | lim D Q _ he ih =>
    exact JointAt.limits (X:=fun _ => x) (Y:=fun _ => y) (fun _ => mx) (fun _ => my) ih
      (Eventually.of_forall fun _ => he _) (Eventually.of_forall fun _ => he _)

end
end Bethe.Tree
