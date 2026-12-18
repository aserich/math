module
public import Bethe.BorelPaint
public import Bethe.WeakLocalLimits

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Ball
variable {T S : Tree} {P : Paint} {W : ℝ} {D : ℕ → Paint} {f : ℕ → ℝ}

theorem palette_eventual (h : ∀ x, ∀ᶠ n in atTop, (D n).mark x = P.mark x)
    (r : ℕ) (v : T.V) :
    ∀ᶠ n in atTop, T.code (D n) r v = T.code P r v := by
  induction r generalizing v with
  | zero =>
    filter_upwards [h (T.b v)] with n hn
    simp [code,hn]
  | succ r ih =>
    have hh (i : ℕ) (_ : i ∈ T.ports v) := (h (T.w v i)).and (ih (T.move v i))
    filter_upwards [ih v,(eventually_all_finset _).mpr hh] with n hn hh
    rw [code,code,hn]
    apply congrArg number
    exact Prod.ext rfl (bag_equiv.mpr ⟨Equiv.refl _,fun i =>
      Prod.ext (hh i i.property).1 (hh i i.property).2⟩)

theorem palette_limit (h : ∀ x, ∀ᶠ n in atTop, (D n).mark x = P.mark x)
    (T : Tree) (r : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    Tendsto (fun n => T.test (D n) r f) atTop (𝓝 (T.test P r f)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=T.μ)
    (F:=fun n v => f (T.code (D n) r v)) (fun _ => 1)
    (fun n => (meas_discrete f (T.mcode (D n) r)).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun v => by rw [Real.norm_eq_abs];exact hf _)
    (Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_)
  filter_upwards [palette_eventual h r v] with n hn
  rw [hn]

/-- Passing all null-boundary tests identifies the law even on
measurable partitions whose boundaries have positive probability. -/
theorem Weak.same (h : T.Weak (fun _ => S)) : T.Same S := by
  intro P
  have hp := generates (count_singular T) P
  induction hp with
  | cuts A ha =>
    exact fun r f hf => tendsto_nhds_unique (h.threshold ha r f hf) tendsto_const_nhds
  | @coarser P Q _ he ih =>
    intro r f hf
    obtain ⟨g,hg,hh⟩ := represent (P:=P) (r:=r) (fun _ => True) 1 zero_le_one
      (fun S _ v => f (S.code Q r v)) (fun _ _ _ => hf _)
      (fun _ _ _ _ _ _ h' => congrArg f (code_map he h'))
    have hl (R : Tree) : R.test Q r f = R.test P r g :=
      integral_congr_ae (Eventually.of_forall (hh R trivial))
    rw [hl,hl,ih r g hg]
  | lim P Q _ he ih =>
    intro r f hf
    exact tendsto_nhds_unique (palette_limit he T r hf)
      ((palette_limit he S r hf).congr' (Eventually.of_forall fun n => (ih n r f hf).symm))

theorem same_iff_weak (hT : T.Bounded W) (hS : S.Bounded W) :
    T.Same S ↔ T.Weak (fun _ => S) :=
  ⟨fun h => (h.local_const W).weak hT (fun _ => hS),Weak.same⟩

theorem weakLocal_unique {G : ℕ → Graph} {M : ∀ n, Model (G n)}
    (h : WeakLocal M T) (h' : WeakLocal M S) : T.Same S := by
  apply Weak.same
  intro r C F hF
  rw [tendsto_nhds_unique (h r C F hF) (h' r C F hF)]
  exact tendsto_const_nhds

end
end Bethe.Tree
