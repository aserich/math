module
public import Planting.Survival

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

def totalOn {I : Type} [Fintype I] (S : Finset I) (f : I → ℝ) :=
  av univ fun i => if i ∈ S then f i else 0

def mass {I : Type} [Fintype I] (S : Finset I) := prob univ (fun i => i ∈ S)

theorem restrict_av {I : Type} [Fintype I] (S : Finset I) (f : I → ℝ) :
    av S f = totalOn S f / mass S := av_leave I S f

theorem restrict_mul {I : Type} [Fintype I] (S : Finset I) (f : I → ℝ)
    (hu : 0 < mass S) : av S f * mass S = totalOn S f :=
  (congrArg (· * mass S) (restrict_av S f)).trans (div_mul_cancel₀ _ hu.ne')

/-- Removing duplicate-labelled edges costs at most the mass on configurations
whose short cycles meet. No cancellation or boundedness of the density is needed. -/
theorem trimmed (P : Params r s d) (f g : ∀ X : Batch r s d, Wire X → ℝ)
    (hf : ∀ X e, |f X e| ≤ g X e)
    (hg : Tendsto (fun X => av univ (fun e => g X e * (if ¬Spaced 2 e then 1 else 0)))
      (large r s d) (𝓝 0)) {a : ℝ}
    (ht : Tendsto (fun X => av (avoid (start d) X) (f X)) (large r s d) (𝓝 a)) :
    Tendsto (fun X => av (keep X) (f X)) (large r s d) (𝓝 a) := by
  let H := start d
  let p := noRate d (r+s) H
  have hp : 0 < p := exp_pos _
  let Y := fun X => totalOn (avoid H X) (f X)
  let Z := fun X => totalOn (keep X) (f X)
  have he : Tendsto Y (large r s d) (𝓝 (a*p)) := by
    refine (ht.mul (avoid_limit P H)).congr' ?_
    filter_upwards [(avoid_limit P H).eventually (lt_mem_nhds hp)] with X hx
    exact restrict_mul _ _ hx
  have ha (X : Batch r s d) : |Z X - Y X| ≤
      av univ (fun e => g X e * (if ¬Spaced 2 e then 1 else 0)) := by
    unfold Y Z totalOn
    rw [← av_sub]
    refine (av_abs _ _).trans (av_mono ?_)
    intro e _
    have hh := hf X e
    have hu := (abs_nonneg _).trans hh
    by_cases hw : e ∈ keep X
    · have he' : e ∈ avoid H X := retain_sub X hw
      by_cases hs : Spaced 2 e <;> simp [hw,he',hs,hu]
    by_cases hv : e ∈ avoid H X
    · have hs : ¬Spaced 2 e := fun h => hw (keep_spaced P hv h)
      simpa [hw,hv,hs] using hh
    by_cases hs : Spaced 2 e <;> simp [hw,hv,hs,hu]
  have hu : Tendsto Z (large r s d) (𝓝 (a*p)) := by
    have hu := he.sub hg
    have hl := he.add hg
    rw [sub_zero] at hu
    rw [add_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu hl
      (fun X => by linarith [(abs_le.mp (ha X)).1])
      (fun X => by linarith [(abs_le.mp (ha X)).2])
  have ht' := hu.div (mass_limit P) hp.ne'
  rw [show noRate d (r+s) (start d) = p from rfl, mul_div_cancel_right₀ _ hp.ne'] at ht'
  exact ht'.congr fun X => (restrict_av (keep X) (f X)).symm

theorem retain_tilt (P : Params r s d) :
    Tendsto (fun X => av (keep X) (Y X)) (large r s d)
      (𝓝 (exp (-drift d (r+s) (start d)))) :=
  trimmed P Y Y (fun X e => (abs_of_nonneg (Y_nonneg X e)).le)
    (planted_spacing P 2) (tiltMass_limit P (start d))

end
end Occupy.Dual
