module
public import Incidence.ErasureFormula

@[expose] public section
open Real Finset Filter Topology MeasureTheory Sockets Selection OnePool
noncomputable section
namespace Codes.Parallel
open Codes.BEC Codes.MET Codes.Density Codes.Density.Stability
variable {x : MET.State 3} {L : Rate Bool} {b : ℝ}


theorem noisy {z : Belief} (hh : 0 < av z entropy) : OnePool.moment z 0 < 1 := by
  by_contra! h
  have he (n : ℕ) : OnePool.moment z n = 1 := by
    induction n with
    | zero => exact le_antisymm (moment_range _ _).2 h
    | succ n ih =>
      have h₀ : OnePool.moment z 0 = 1 := le_antisymm (moment_range _ _).2 h
      have hu : ∀ p : Bias, mon n (mag p) + mon 0 (mag p) - 1 ≤ mon (n+1) (mag p) := by
        intro p
        have hp : (mag p)^2 ≤ 1 := by simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (mag_bound p) (n:=2)
        have hq : (mag p)^(2*(n+1)) ≤ 1 := by
          rw [pow_mul]
          exact pow_le_one₀ (sq_nonneg _) hp
        rw [mon,mon,mon,mul_add 2 (n+1),mul_one,pow_add]
        norm_num
        linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hp)]
      have hb := av_mono z (((mon_ct n).add (mon_ct 0)).sub continuous_const) (mon_ct (n+1)) hu
      change av z (fun p => (mon n (mag p) + mon 0 (mag p)) - 1) ≤ _ at hb
      have ha : Continuous fun p => mon n (mag p) + mon 0 (mag p) := (mon_ct n).add (mon_ct 0)
      rw [av_sub _ ha continuous_const,av_const,
        av_add _ (mon_ct n) (mon_ct 0)] at hb
      exact le_antisymm (moment_range _ _).2 (by
        change OnePool.moment z n + OnePool.moment z 0 - 1 ≤ OnePool.moment z (n+1) at hb
        rwa [ih,h₀,add_sub_cancel_right] at hb)
  have hz := entropy_series z
  simp only [he,sub_self,mul_zero] at hz
  have := hz.unique hasSum_zero
  exact hh.ne this.symm

def bitAt (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
def checkAt (_ : Fin 3) : Fin 1 := 0
def signal (L : Rate Bool) (a : Fin 2) := if a = 0 then skipObs else L

theorem three (D : Fin 3 → Rate Bool) : stack D = D 0 ⋆ₛ (D 1 ⋆ₛ D 2) := by
  simp only [stack_next,stack_nil,together_skip]
  rfl

theorem check_set (r : Fin 1) : atCheck checkAt r = univ := by
  ext j
  simp [check_mem,Subsingleton.elim r (checkAt j)]

theorem laws (h : DE bitAt checkAt id (signal L) x = x) :
    x 0 = out fair (broadcast checkAt x 1) ∧
    x 1 = out fair (broadcast checkAt x 0) ∧ x 2 = out fair L := by
  have hu (i) := (congrFun h i).symm.trans (at_edge bitAt checkAt x (signal L) i)
  refine ⟨(hu _).trans ?_,(hu _).trans ?_,(hu _).trans ?_⟩ <;>
    norm_num [hole,three,signal,omitAt,Function.update,keepFor,bitAt]

theorem erased (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) : x 0 = pureLaw fair ∧ x 1 = pureLaw fair := by
  have hρ := noisy (z:=out fair L) hh
  obtain ⟨h0,h1,h2⟩ := laws h
  have moment_at (i) (n) :
      OnePool.moment (out fair (broadcast checkAt x i)) n =
        ∏ j ∈ univ.erase i, OnePool.moment (x j) n := by
    rw [broadcast,check_set,incoming_moments _ (mem_univ i)]
  have he (u : Belief) (hu : OnePool.moment u 0 =
      OnePool.moment u 0 * OnePool.moment (out fair L) 0) : u = pureLaw fair := by
    by_contra hh'
    exact hu.not_gt (mul_lt_of_lt_one_right (moment_pos hh' 0) hρ)
  constructor
  · apply he
    have h₀ := (congrArg (fun z => OnePool.moment z 0) h0).trans (moment_at 1 0)
    rwa [show (univ : Finset (Fin 3)).erase 1 = {0,2} by decide,
      prod_pair (by decide : (0 : Fin 3) ≠ 2),h2] at h₀
  apply he
  have h₁ := (congrArg (fun z => OnePool.moment z 0) h1).trans (moment_at 0 0)
  rwa [show (univ : Finset (Fin 3)).erase 0 = {1,2} by decide,
    prod_pair (by decide : (1 : Fin 3) ≠ 2),h2] at h₁
end Codes.Parallel
