module
public import Planting.Tight

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

def error (r h L n m d k : ℕ) :=
  av (allowed n m d k h) (fun e => (density r h e - estimate h L e)^2)

theorem common_proxy (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in sizes r s d,
      error r h L n (d*n/(r+s)) d (r+s) < ε := by
  filter_upwards [estimate_close P sub h hε] with L hL
  refine indices_pass P (p:=fun n m => error r h L n m d (r+s) < ε) ?_
  filter_upwards [hL] with X hx
  unfold error
  simp only [density_eq h X]
  exact hx

theorem jointly_admissible (P : Params r s d) (hk : r+s = r'+s') :
    (sizes r s d ⊓ sizes r' s' d).NeBot := by
  let f := fun i : ℕ => (r+s)*i
  have he : Tendsto f atTop (sizes r s d ⊓ sizes r' s' d) := by
    have hu : Tendsto f atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun i => Nat.le_mul_of_pos_left i (Nat.add_pos_left P.hr s)) tendsto_id
    unfold sizes
    rw [← hk]
    refine tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨hu,tendsto_principal.mpr
      (Eventually.of_forall ?_)⟩,tendsto_inf.mpr ⟨hu,tendsto_principal.mpr
        (Eventually.of_forall ?_)⟩⟩
    · exact fun i => ⟨⟨d*i,by unfold f; ring⟩,⟨r*i,by unfold f; ring⟩⟩
    exact fun i => ⟨⟨d*i,by unfold f; ring⟩,⟨r'*i,by unfold f; ring⟩⟩
  exact he.neBot

theorem common_fluctuations (P : Params r s d) (Q : Params r' s' d)
    (hk : r+s = r'+s') (sub : (d:ℝ) < critical r s) (sub' : (d:ℝ) < critical r' s') (h : ℕ) :
    Tendsto (fun n => av (allowed n (d*n/(r+s)) d (r+s) h)
      (fun e => (density r h e - density r' h e)^2))
      (sizes r s d ⊓ sizes r' s' d) (𝓝 0) := by
  refine rare (fun _ => av_nonneg fun _ _ => sq_nonneg _) fun ε hε => ?_
  have hB := common_proxy Q sub' h (show 0 < ε/4 by positivity)
  rw [← hk] at hB
  obtain ⟨L,hL,hL'⟩ := ((common_proxy P sub h (show 0 < ε/4 by positivity)).and hB).exists
  filter_upwards [hL.filter_mono inf_le_left,hL'.filter_mono inf_le_right] with n hn hn'
  refine lt_of_le_of_lt ?_ (show 2*error r h L n (d*n/(r+s)) d (r+s) +
    2*error r' h L n (d*n/(r+s)) d (r+s) < ε by linarith only [hn,hn'])
  rw [error,error,← mul_av,← mul_av,← av_add]
  apply av_mono
  intro e _
  nlinarith only [sq_nonneg (density r h e + density r' h e - 2*estimate h L e)]

end
end Occupy.Statement
