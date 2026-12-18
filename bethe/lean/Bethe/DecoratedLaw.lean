module
public import Bethe.WeakLaw
public import Bethe.Ink

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Ball
variable {T S : Tree} {x : T.V → ℝ} {y : S.V → ℝ} {P Q Q' : Paint}
  {a : T.V} {b : S.V} {r : ℕ} {c W t L : ℝ} {f : ℕ → ℝ}

/-- Joint finite observations of the original marks and a real vertex decoration.
The original marks and the auxiliary ones can be quantized separately. -/
def enriched (T : Tree) (P Q : Paint) (x : T.V → ℝ) : T.Ink where
  vertex v := number (P.mark (T.b v),Q.mark (x v))
  edge v i := P.mark (T.w v i)
  reverse v i hi := congrArg P.mark (T.same v i hi)

theorem enriched_m (P Q : Paint) (hx : Measurable x) : (T.enriched P Q x).measurable :=
  ⟨meas_discrete number ((P.meas.comp T.mb).prodMk (Q.meas.comp hx)),
    fun i => P.meas.comp (T.mw i)⟩

def jointTest (T : Tree) (P Q : Paint) (x : T.V → ℝ) (r : ℕ) (f : ℕ → ℝ) :=
  ∫ v, f ((T.enriched P Q x).node r v) ∂T.μ

def JointAt (T S : Tree) (x : T.V → ℝ) (y : S.V → ℝ) (Q : Paint) :=
  ∀ (P : Paint) (r : ℕ) (f : ℕ → ℝ), (∀ i, |f i| ≤ 1) →
    T.jointTest P Q x r f = S.jointTest P Q y r f

def JointLaw (T S : Tree) (x : T.V → ℝ) (y : S.V → ℝ) := ∀ Q, T.JointAt S x y Q

theorem enriched_map (he : ∀ a b, colored Q a b → colored Q' a b)
    (h : (T.enriched P Q x).node r a = (S.enriched P Q y).node r b) :
    (T.enriched P Q' x).node r a = (S.enriched P Q' y).node r b := by
  refine Ink.map h (fun u v hv => ?_) (fun _ _ _ _ hh => hh)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (number_inj hv)
  exact congrArg number (Prod.ext h₁ (he _ _ h₂))

theorem JointAt.coarser (h : T.JointAt S x y Q) (he : ∀ a b, colored Q a b → colored Q' a b) :
    T.JointAt S x y Q' := by
  intro P r f hf
  let B (i j : ℕ) := ∃ (R : Tree) (z : R.V → ℝ) (v : R.V),
    (R.enriched P Q z).node r v = i ∧ (R.enriched P Q' z).node r v = j
  let g (i : ℕ) := if a : ∃ j, B i j then a.choose else 0
  have hh (R : Tree) (z : R.V → ℝ) (v : R.V) :
      g ((R.enriched P Q z).node r v) = (R.enriched P Q' z).node r v := by
    have h₀ : ∃ j, B ((R.enriched P Q z).node r v) j := ⟨_,R,z,v,rfl,rfl⟩
    obtain ⟨U,w,u,h₁,h₂⟩ := h₀.choose_spec
    rw [show g _ = _ from dite_eq_left h₀,← h₂]
    exact enriched_map he h₁
  have h' := h P r (f ∘ g) (fun _ => hf _)
  simpa only [jointTest,Function.comp_apply,hh] using h'

theorem enriched_rule (F : Rule c)
    (h : T.code (P.join F.P) (r+F.r) a = S.code (P.join F.P) (r+F.r) b) :
    (T.enriched P Q (F.run T)).node r a = (S.enriched P Q (F.run S)).node r b := by
  induction r generalizing a b with
  | zero =>
    rw [zero_add] at h
    obtain ⟨hm,hd⟩ := code_base (left_code h)
    exact congrArg number (Prod.ext (congrArg number (Prod.ext hm (congrArg Q.mark
      (F.agree (right_code h))))) hd)
  | succ r ih =>
    rw [Nat.succ_add] at h
    obtain ⟨hp,e,he⟩ := code_step.mp h
    exact Ink.step.mpr ⟨ih hp,e,fun i =>
      ⟨(Prod.mk.inj (number_inj (he i).1)).1,ih (he i).2⟩⟩

theorem Same.rule_law (h : T.Same S) (F : Rule c) : T.JointLaw S (F.run T) (F.run S) :=
  fun Q P r f hf => h.integral (H:=fun _ => True) trivial trivial (P.join F.P) (r+F.r)
    (fun R _ v => f ((R.enriched P Q (F.run R)).node r v))
    (fun _ _ _ => hf _) (fun _ _ _ _ _ _ he => congrArg f (enriched_rule F he))

end
end Bethe.Tree
