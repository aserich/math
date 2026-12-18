module
public import Profiles.Bridge

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}

variable {f : Fin k → Fin n}

theorem update_key (e : Function.Injective f) (z : Fin n → X) (j : Fin k) (v : X) :
    Function.update z (f j) v ∘ f = Function.update (z ∘ f) j v := by
  funext i
  by_cases h : i = j
  · simp [h]
  simp [Function.update_of_ne (e.ne h),Function.update_of_ne h]

theorem tensor_sub [TopologicalSpace X] {D : Fin n → Eval X}
    (h : ∀ i, Mean (D i)) (e : Function.Injective f)
    {g : (Fin k → X) → ℝ} (hg : Continuous g) :
    tensor D (fun z => g (z ∘ f)) = tensor (D ∘ f) g := by
  induction k with
  | zero =>
    have he (z : Fin n → X) : z ∘ f = Fin.elim0 := Subsingleton.elim _ _
    simp only [tensor,he,(tensor_mean h).const]
  | succ k ih =>
    let v := Fin.tail f
    have ev : Function.Injective v := e.comp (Fin.succ_injective _)
    have hc : Continuous (fun z : Fin n → X => g (z ∘ f)) :=
      hg.comp (continuous_pi fun i => continuous_apply (f i))
    have hu (z : Fin n → X) (x : X) :
        Function.update z (f 0) x ∘ f = Fin.cons x (z ∘ v) := by
      rw [update_key e]
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [v,Fin.tail]
    rw [← tensor_resample h hc (f 0)]
    simp_rw [hu]
    rw [(tensor_mean h).flip (h (f 0)).toRegular
      (f := fun z x => g (Fin.cons x (z ∘ v)))
      (hg.comp ((consWord_ct k).comp (continuous_snd.prodMk
        (continuous_pi fun i => (continuous_apply (v i)).comp continuous_fst)))),tensor]
    exact congrArg (D (f 0)) (funext fun x => ih ev
      (g := fun w => g (Fin.cons x w))
      (hg.comp ((consWord_ct k).comp (continuous_const.prodMk continuous_id))))

theorem stack_sub {D : Fin n → Rate S} {E : Fin k → Rate S} (hb : 1 ≤ b)
    (h : ∀ i, Chan (D i) b) (e : Function.Injective f)
    (hm : ∀ j, Same (D (f j)) (E j)) (h0 : ∀ i ∉ Set.range f, D i = skipObs) :
    Same (stack D) (stack E) := by
  induction k generalizing D with
  | zero =>
    have he : D = vacant S n := funext fun i => h0 i fun ⟨j,_⟩ => j.elim0
    rw [he,stack_nil,stack_blank];exact Same.refl _
  | succ k ih =>
    let v := Fin.tail f
    have ev : Function.Injective v := e.comp (Fin.succ_injective _)
    have hl := omit_chan hb h (f 0)
    have hm' (i) : Same (omitAt D (f 0) (v i)) (Fin.tail E i) := by
      rw [omitAt,Function.update_of_ne (show v i ≠ f 0 from e.ne (Fin.succ_ne_zero i))]
      exact hm i.succ
    have h0' (i) (hi : i ∉ Set.range v) : omitAt D (f 0) i = skipObs := by
      by_cases hg : i = f 0
      · simp [omitAt,hg]
      rw [omitAt,Function.update_of_ne hg]
      apply h0
      rintro ⟨j,hj⟩
      cases j using Fin.cases with
      | zero => exact hg hj.symm
      | succ j => exact hi ⟨j,hj⟩
    rw [stack_next E]
    refine Sockets.eq_trans (stack_split hb h (f 0)) ?_
    refine Sockets.eq_trans ((stack_chan hb hl).flip (h _)) ?_
    exact Sockets.eq_trans (same_right (stack_chan hb hl).toRegular (hm 0))
      (same_left _ (ih hl ev hm' h0'))

end
end Profiles

