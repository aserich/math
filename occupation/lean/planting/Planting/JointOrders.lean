module
public import Planting.Observed

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

open Occupy.Planting
variable {r' s' : ℕ}

def actualError (r L n m d k : ℕ) :=
  av (retained n m d k) (fun e => (observed r e - estimate (start d) L e)^2)

theorem dual_estimate (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ m in orders r (r+s) d, actualError r L (m*(r+s)/d) m d (r+s) < ε := by
  filter_upwards [close_scaled P sub (start d) keep (retain_tilt P) (mass_limit P) hε] with L hL
  refine along P (p:=fun n m => actualError r L n m d (r+s) < ε) ?_
  filter_upwards [hL] with X hx
  unfold actualError
  simp only [observed_eq X]
  exact hx

theorem joint_orders (hd : 0 < d) (r r' k : ℕ) :
    (orders r k d ⊓ orders r' k d).NeBot := by
  let f := fun i : ℕ => d*i
  have hh (r : ℕ) : Tendsto f atTop (orders r k d) := by
    refine tendsto_inf.mpr ⟨tendsto_atTop_mono
      (f:=id) (fun i => Nat.le_mul_of_pos_left i hd) tendsto_id,
      tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    exact fun i => ⟨⟨i*k,by unfold f;ring⟩,⟨i*r,by unfold f;ring⟩⟩
  exact (tendsto_inf.mpr ⟨hh r,hh r'⟩).neBot

def diffSq (r r' : ℕ) (S : Finset (Family m)) :=
  av S (fun E => (rel r S E - rel r' S E)^2)

theorem compare (X : Batch r s d) (r' L : ℕ) :
    diffSq r r' (families X.n X.m d (r+s)) ≤
      2 * actualError r L X.n X.m d (r+s) + 2 * actualError r' L X.n X.m d (r+s) := by
  rw [diffSq,← forget X, actualError,actualError, ←mul_av,←mul_av,←av_add]
  apply av_mono
  intro e he
  rw [← always r X he,← always r' X he]
  nlinarith only [sq_nonneg (observed r e + observed r' e - 2*estimate (start d) L e)]

theorem dual_same (P : Params r s d) (Q : Params r' s' d) (hk : r+s = r'+s')
    (sub : (d:ℝ) < critical r s) (sub' : (d:ℝ) < critical r' s') :
    Tendsto (fun m => diffSq r r' (families (m*(r+s)/d) m d (r+s)))
      (orders r (r+s) d ⊓ orders r' (r+s) d) (𝓝 0) := by
  refine rare (fun _ => av_nonneg fun _ _ => sq_nonneg _) fun ε hε => ?_
  have hB := dual_estimate Q sub' (show 0 < ε/4 by positivity)
  rw [← hk] at hB
  obtain ⟨L,hL,hL'⟩ := ((dual_estimate P sub (show 0 < ε/4 by positivity)).and hB).exists
  have he := along P (p:=fun n m => diffSq r r' (families n m d (r+s)) ≤
    2 * actualError r L n m d (r+s) + 2 * actualError r' L n m d (r+s))
    (Eventually.of_forall fun X => compare X r' L)
  filter_upwards [(he.and hL).filter_mono inf_le_left,hL'.filter_mono inf_le_right]
    with m hh hm'
  exact hh.1.trans_lt (by linarith only [hh.2,hm'])

end
end Occupy.Dual
