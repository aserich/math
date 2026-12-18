module
public import Bethe.Tilt

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

def Dist.var {X : Type} [Fintype X] (p : Dist X) (f : X → ℝ) :=
  p.E (fun i => (f i)^2) - (p.E f)^2

namespace Model
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


def tilt (s : ℝ) (hs : 0 ≤ s) : Model G where
  c := M.c
  b := addField M.b s
  w := scaleW M.w s
  hc := M.hc
  hb := fun i => add_nonneg (M.hb i) hs
  hw := nn_scale M.hw s

def total (A : Finset G.E) := bitMass A + ∑ i, M.clr i A

def variance (F H : Finset G.E) := (M.law F H).var M.total

def heat (a s : ℝ) := fk M.hc (addField M.b s) (nn_scale M.hw (a*s)) univ

def moment (a s : ℝ) := (M.heat a s).E (tiltScore M.b M.c a s)

def response (a s : ℝ) :=
  (M.heat a s).E (fun A => deriv (fun t => tiltScore M.b M.c a t A) s)

theorem heat_E (a s : ℝ) (f : Finset G.E → ℝ) :
    (M.heat a s).E f * tiltZ M.b M.w M.c a s = ∑ A, tiltW M.b M.w M.c a s A * f A := by
  simpa only [heat,tiltZ,tiltW,Zsub_all,powerset_univ] using
    fk_E M.hc (addField M.b s) (nn_scale M.hw (a*s)) univ f

theorem heat_pos (a s : ℝ) : 0 < tiltZ M.b M.w M.c a s :=
  Z_pos M.hc _ (nn_scale M.hw _)

theorem logZ_diff (a s : ℝ) :
    HasDerivAt (fun t => log (tiltZ M.b M.w M.c a t)) (M.moment a s) s := by
  have h := (tiltZ_diff M.b M.w M.hc a s).log (M.heat_pos _ _).ne'
  rw [← heat_E,mul_div_cancel_right₀ _ (M.heat_pos _ _).ne'] at h
  exact h

theorem joint_diff (a s : ℝ) :
    HasDerivAt (fun t => M.moment a t * tiltZ M.b M.w M.c a t)
      (((M.heat a s).E (fun A => (tiltScore M.b M.c a s A)^2) + M.response a s)
        * tiltZ M.b M.w M.c a s) s := by
  have h := HasDerivAt.fun_sum (u:=univ) fun A _ =>
    (tiltW_diff M.b M.w M.hc a s A).fun_mul (score_diff M.b M.hc a s A).hasDerivAt
  unfold moment response
  simp only [add_mul,M.heat_E,← sum_add_distrib]
  convert h using 1
  apply sum_congr rfl
  intro A _
  ring

theorem moment_diff (a s : ℝ) :
    HasDerivAt (M.moment a) ((M.heat a s).var (tiltScore M.b M.c a s) + M.response a s) s := by
  have h := tiltZ_diff M.b M.w M.hc a s
  rw [← M.heat_E] at h
  have hd := (M.joint_diff a s).fun_div h (M.heat_pos _ _).ne'
  have hn := (M.heat_pos a s).ne'
  convert hd using 1
  · ext t; rw [mul_div_cancel_right₀ _ (M.heat_pos _ _).ne']
  unfold Dist.var moment; field_simp;ring

theorem response_nn (a s : ℝ) : 0 ≤ M.response a s :=
  (M.heat a s).nonneg (fun A => (score_mono M.b M.hc a A).deriv_nonneg)

theorem moment_bound (s : ℝ) : M.moment 1 s ∈ Set.Icc (0:ℝ) (G.m + G.n) := by
  apply Dist.bounds
  intro A
  unfold tiltScore bitMass
  rw [one_mul]
  have ha (i : G.V) : UnitProb (G.color M.c (addField M.b s) A i) := spin_unit M.hc _
  constructor
  · exact add_nonneg (by positivity) (sum_nonneg fun i _ => (ha i).1)
  apply add_le_add (Nat.cast_le.mpr (card_le_univ _))
  simpa [n] using (sum_le_sum (s:=univ) fun i _ => (ha i).2)

theorem tilt_var (s : ℝ) (hs : 0 ≤ s) :
    (M.tilt s hs).variance univ ∅ = (M.heat 1 s).var (tiltScore M.b M.c 1 s) := by
  have he (t : ℝ) (h : t=s) :
      fk M.hc (addField M.b s) (nn_scale M.hw t) univ = (M.tilt s hs).law univ ∅ := by
    subst t; rw [law_free]; rfl
  rw [variance,heat,he _ (one_mul s)]
  apply congrArg
  funext A; rw [tiltScore,one_mul];rfl

/-- Choose the perturbation by a mean-value argument. The variance of
the conditional mean given the bits suffices in the reveal recursion. -/
theorem choose_tilt {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, ∃ hs : 0 ≤ s, η ≤ s ∧ s ≤ 2*η ∧
      (M.tilt s hs).variance univ ∅ ≤ (G.m + G.n)/η := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (M.moment 1)
    (fun t => (M.heat 1 t).var (tiltScore M.b M.c 1 t) + M.response 1 t)
    (show η < 2*η by linarith)
    (fun t _ => (M.moment_diff 1 t).continuousAt.continuousWithinAt)
    (fun t _ => M.moment_diff 1 t)
  refine ⟨s,hη.le.trans hs.1.le,hs.1.le,hs.2.le,?_⟩
  rw [M.tilt_var]
  rw [show 2*η-η=η by ring] at he
  exact (le_add_of_nonneg_right (M.response_nn 1 s)).trans (he.trans_le
    (div_le_div_of_nonneg_right ((sub_le_self _ (M.moment_bound η).1).trans
      (M.moment_bound _).2) hη.le))

end Model
end
end Bethe
