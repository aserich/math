module
public import Planting.Energy

@[expose] public section
namespace Occupy.Planting
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

def rms {I : Type} (S : Finset I) (f : I → ℝ) := √(av S fun x => f x ^2)

theorem rms_sq {I : Type} (S : Finset I) (f : I → ℝ) :
    (rms S f)^2 = av S (fun x => f x ^2) :=
  sq_sqrt (av_nonneg fun _ _ => sq_nonneg _)

theorem rms_sub {I : Type} (S : Finset I) (f g : I → ℝ) :
    dist (rms S f) (rms S g) ≤ rms S (fun i => f i - g i) := by
  rw [Real.dist_eq]
  have H := le_sqrt_of_sq_le (av_cauchy S f g)
  rw [sqrt_mul (av_nonneg fun _ _ => sq_nonneg _)] at H
  change _ ≤ rms S f * rms S g at H
  refine le_sqrt_of_sq_le ?_
  rw [sq_abs,sub_sq,rms_sq,rms_sq]
  simp only [sub_sq, av_add, av_sub, mul_assoc (2:ℝ), mul_av]
  linarith only [H]

theorem scaled_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    (S : ∀ X : Batch r s d, Finset (Wire X))
    (hm : Tendsto (fun X => av (S X) (Y X)) (large r s d) (𝓝 (exp (-drift d (r+s) h))))
    (hp' : Tendsto (fun X => prob univ (fun e => e ∈ S X)) (large r s d)
      (𝓝 (noRate d (r+s) h)))
    (hs : ∀ L, Tendsto (fun X => av (S X) (fun e => estimate h L e ^ 2)) (large r s d)
      (𝓝 (budget d (r+s) (h+L) / budget d (r+s) h))) :
    Tendsto (fun X => av (S X) (fun e => scaled S X e ^2)) (large r s d)
       (𝓝 (secondLimit r s d / budget d (r+s) h)) := by
  let k := r+s
  let u := fun L => √(budget d k (h+L) / budget d k h)
  let v := fun X : Batch r s d => rms (S X) (scaled S X)
  have hc : ∀ ε > 0, ∀ᶠ L in atTop, ∀ᶠ X in large r s d, dist (v X) (u L) < ε := by
    intro ε hε
    have hh := half_pos hε
    filter_upwards [close_scaled P sub h S hm hp' (sq_pos_of_pos hh)] with L hL
    filter_upwards [hL,Metric.tendsto_nhds.mp (hs L).sqrt _ hh] with X he hm
    let a := rms (S X) (estimate h L)
    refine lt_of_le_of_lt (dist_triangle (v X) a (u L)) ?_
    have hf := (rms_sub (S X) (scaled S X) (estimate h L)).trans_lt
      ((sqrt_lt (av_nonneg fun _ _ => sq_nonneg _) hh.le).mpr he)
    exact (add_lt_add hf hm).trans_le (add_halves ε).le
  have := large_nonempty (r:=r) (s:=s) P.hd
  obtain ⟨z,hz,hv⟩ := limits_agree u v hc
  have gg : Tendsto u atTop (𝓝 √(secondLimit r s d / budget d k h)) :=
    (((budget_limit P sub).comp
      (tendsto_atTop_mono (fun x => Nat.le_add_left x h) tendsto_id)).div_const _).sqrt
  rw [tendsto_nhds_unique hz gg] at hv
  have hh := hv.pow 2
  rw [sq_sqrt (show 0 ≤ secondLimit r s d / budget d k h from div_nonneg (sqrt_nonneg _) (exp_pos _).le)] at hh
  exact hh.congr fun X => rms_sq _ _

theorem conditioned_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ) :
    Tendsto (fun X => av (avoid h X) (fun e => normalized h X e ^2)) (large r s d)
       (𝓝 (secondLimit r s d / budget d (r+s) h)) :=
  scaled_limit P sub h (avoid h) (tiltMass_limit P h) (avoid_limit P h) (estimate_limit P h)

end
end Occupy.Planting
