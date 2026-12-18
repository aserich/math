module
public import Incidence.ObservedEntropy
public import OnePool.Channels

@[expose] public section
open Real Finset Filter Topology MeasureTheory
noncomputable section
namespace Profiles
open Sockets Selection


namespace Observed
open OnePool
variable {X : Type} [Fintype X]

/-- A deterministic output with a fair binary reference. -/
def redundant (X : Type) := pull (localTest (fun _ => atom false)) (fun _ : X => false)

theorem redundant_gain (p : Selection.Dist X) :
    gain (redundant X) p = log 2 := by
  rw [redundant,gain_pull]
  simp only [gain,localTest,draw,Selection.Dist.uniform_E,ridge,
    Selection.Dist.const, Fintype.card_bool, Fintype.sum_bool,atom_apply,phi]
  norm_num
  ring

theorem repeated (p : Selection.Dist X) (r : ℕ) :
    gain (stack fun _ : Fin r => redundant X) p = (r:ℝ) * log 2 := by
  have hc : Chan (redundant X) 2 := by
    have hh := (local_block fun _ => atom false).toChan.lift_map (fun _ : X => false)
    norm_num at hh
    exact hh
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [stack_next]
    change gain (redundant X ⋆ₛ stack fun _ : Fin r => redundant X) p = _
    rw [hc.chain (stack_chan (b:=2) (by norm_num) (fun _ => hc)),
      redundant_gain]
    change _ + av _ (gain (stack fun _ : Fin r => redundant X)) = _
    rw [funext ih,av_const,Nat.cast_succ];ring

theorem added {L : Rate X} {b : ℝ} (h : Chan L b) (p : Selection.Dist X) (r : ℕ) :
    gain (L ⋆ₛ stack fun _ : Fin r => redundant X) p =
      gain L p + (r:ℝ) * log 2 := by
  have hc : Chan (redundant X) (max 2 (Fintype.card Bool:ℝ)) := (local_block fun _ => atom false).toChan.lift_map (fun _ : X => false)
  rw [h.chain (stack_chan (by norm_num) (fun _ => hc)),funext (fun p => repeated p r),av_const]

/-- The probability of a perturbation goes to zero. At size n the added
n² reports nevertheless contribute exactly log 2 in expected divergence
per variable. -/
theorem rare {L : Rate X} {b : ℝ} (h : Chan L b) (p : Selection.Dist X) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < n → (n:ℝ)⁻¹ * ((gain
      (L ⋆ₛ stack fun _ : Fin (n^2) => redundant X) p - gain L p) / n) = log 2 := by
  refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,fun n hn => ?_⟩
  rw [added h,add_sub_cancel_left,Nat.cast_pow]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
end Observed
end Profiles
