module
public import Bethe.Approximate

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W δ ε : ℝ} {d : ℕ} {Q : Palette} {x y : T.V → ℝ}


variable {P : Paint} {S : Tree} {U : ℕ → Tree} {r : ℕ}

/-- Expectation of a finite observation of an unordered rooted tree. -/
def test (T : Tree) (P : Paint) (r : ℕ) (f : ℕ → ℝ) := ∫ v, f (T.code P r v) ∂T.μ

def Same (T S : Tree) : Prop :=
  ∀ (P : Paint) (r : ℕ) (f : ℕ → ℝ), (∀ i, |f i| ≤ 1) → T.test P r f = S.test P r f

theorem Same.refl (T : Tree) : T.Same T := fun _ _ _ _ => rfl
theorem Same.symm (h : T.Same S) : S.Same T := fun P r f hf => (h P r f hf).symm
theorem Same.trans {R : Tree} (h : T.Same S) (h' : S.Same R) :
    T.Same R := fun P r f hf => (h P r f hf).trans (h' P r f hf)

def Observes (T : Tree) (U : ℕ → Tree) (P : Paint) :=
  ∀ (r : ℕ) (f : ℕ → ℝ), (∀ i, |f i| ≤ 1) →
    Tendsto (fun n => (U n).test P r f) atTop (𝓝 (T.test P r f))

/-- Weak convergence of all finite tree observations. The same finite
partition of mark space can be used at every radius, with arbitrarily
small mesh. In particular no atoms on prescribed grid boundaries are
required to have convergent mass. -/
def Local (T : Tree) (U : ℕ → Tree) (W : ℝ) :=
  ∀ δ > 0, ∃ P : Paint, P.Fine W δ ∧ T.Observes U P

theorem Same.local_const (h : T.Same S) (W : ℝ) : T.Local (fun _ => S) W := by
  intro δ hδ
  obtain ⟨P,hP⟩ := fine_exists W hδ
  refine ⟨P,hP,fun r f hf => ?_⟩
  rw [h P r f hf]
  exact tendsto_const_nhds

theorem Observes.bounded (h : T.Observes U P) (r : ℕ) {C : ℝ} (f : ℕ → ℝ)
    (hf : ∀ i, |f i| ≤ C) :
    Tendsto (fun n => (U n).test P r f) atTop (𝓝 (T.test P r f)) := by
  have hc : 0 < C+1 := by linarith only [abs_nonneg (f 0),hf 0]
  have hm (i : ℕ) : |f i/(C+1)| ≤ 1 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc];linarith only [hf i]
  have hh := (h r _ hm).mul_const (C+1)
  simpa only [test,integral_div,div_mul_cancel₀ _ hc.ne'] using hh

theorem Same.bounded (h : T.Same S) (P : Paint) (r : ℕ) {C : ℝ} (f : ℕ → ℝ)
    (hf : ∀ i, |f i| ≤ C) : T.test P r f = S.test P r f := by
  have hc : 0 < C+1 := by linarith only [abs_nonneg (f 0),hf 0]
  have hm (i : ℕ) : |f i/(C+1)| ≤ 1 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc];linarith only [hf i]
  simpa only [test,integral_div,div_mul_cancel₀ _ hc.ne'] using
    congrArg (fun y : ℝ => y * (C+1)) (h P r _ hm)

theorem represent (H : Tree → Prop) (C : ℝ) (hC : 0 ≤ C)
    (F : ∀ (T : Tree), H T → T.V → ℝ)
    (hb : ∀ T h v, |F T h v| ≤ C)
    (he : ∀ (T S : Tree) h h' v u, T.code P r v = S.code P r u → F T h v = F S h' u) :
    ∃ f : ℕ → ℝ, (∀ i, |f i| ≤ C) ∧ ∀ (T : Tree) h v, F T h v = f (T.code P r v) := by
  let R (j : ℕ) (z : ℝ) := ∃ (T : Tree) (h : H T) (v : T.V), T.code P r v = j ∧ F T h v = z
  let g (j : ℕ) := if a : ∃ z, R j z then a.choose else 0
  refine ⟨g,fun j => ?_,fun T h v => ?_⟩
  · by_cases a : ∃ z, R j z
    · obtain ⟨T,h,v,_,hz⟩ := a.choose_spec
      rw [show g j = _ from dite_eq_left a,← hz];exact hb _ _ _
    rw [show g j = _ from dite_eq_right a,abs_zero];exact hC
  have a : ∃ z, R (T.code P r v) z := ⟨_,T,h,v,rfl,rfl⟩
  obtain ⟨S,h',u,hu,hz⟩ := a.choose_spec
  rw [show g _ = _ from dite_eq_left a,← hz]
  exact he _ _ _ _ _ _ hu.symm

theorem Observes.integral (h : T.Observes U P) {H : Tree → Prop} (hT : H T)
    (hU : ∀ n, H (U n)) (r : ℕ) (F : ∀ (T : Tree), H T → T.V → ℝ)
    {C : ℝ} (hb : ∀ T h v, |F T h v| ≤ C)
    (he : ∀ (T S : Tree) h h' v u, T.code P r v = S.code P r u → F T h v = F S h' u) :
    Tendsto (fun n => ∫ v, F (U n) (hU n) v ∂(U n).μ) atTop (𝓝 (∫ v, F T hT v ∂T.μ)) := by
  obtain ⟨f,hf,hh⟩ := represent (r:=r) H (max C 0) (le_max_right _ _) F
    (fun _ _ _ => (hb _ _ _).trans (le_max_left _ _)) he
  simp only [hh]
  exact h.bounded r f hf

end
end Bethe.Tree
