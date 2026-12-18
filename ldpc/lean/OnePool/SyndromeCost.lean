module
public import OnePool.Lifted

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Repeated
theorem known_pull {X Y : Type} [Fintype X] [Fintype Y] (p : Selection.Dist X)
    (L : Rate Y) (f : X → Y) : known p (pull L f) = known (p.image f) L := by
  rw [known,known,Selection.Dist.image_E]
  rfl

variable {k d m n : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
  (L : Fin d → Rate Bool)
  (hL : ∀ i, Chan (L i) 2)

def shift (m : ℕ) (L : Fin d → Rate Bool) :=
  (d:ℝ) * entropy fair - ∑ i, known fair (L i) - m * log 2

def net (e : Design n (fun _ : Fin k => ())) :=
  network (typed v w L).model (Sockets.full Bool k n) e

def rateObs (n) := stack (observed (n:=n) (typed v w L).model)

def checks (e : Design n (fun _ : Fin k => ())) :=
  stack (atRow (typed v w L).model (Sockets.full Bool k n) e)

theorem row_ok (e : Design n (fun _ : Fin k => ())) (i : Fin n) :
    Chan (atRow (typed v w L).model (Sockets.full Bool k n) e i) (2^m) :=
  (stack_chan (D:=fun j => hard (atCheck w j)) (by norm_num)
    (fun _ => (hard_block _).toChan)).lift_map _

theorem checks_ok (e : Design n (fun _ : Fin k => ())) :
    Chan (checks v w L e) ((2^m)^n) :=
  stack_chan (one_le_pow₀ (by norm_num)) (row_ok v w L e)

include hL
theorem rate_obs_ok (n) : Chan (rateObs v w L n) ((2^d)^n) :=
  stack_chan (one_le_pow₀ (by norm_num)) fun i =>
    (testRow_chan (by norm_num) hL).lift_map (fun z : Words n d => z i)

theorem local_cost (i : Fin n) :
    known (iid (typed v w L).model.prior n) (observed (typed v w L).model i) =
      ∑ a, known fair (L a) := by
  rw [observed,known_pull]
  change known ((joint (fun _ : Fin n => (typed v w L).model.prior)).image (fun z => z i)) _ = _
  rw [joint_marginal]
  change known (joint (fun _ : Fin d => fair)) (testRow L) = _
  rw [testRow,known_stack (by norm_num : (1:ℝ) ≤ 2) (fun j => (hL j).lift_map _)]
  refine sum_congr rfl fun a _ => ?_
  rw [known_pull,joint_marginal]

omit hL in
theorem row_cost (e : Design n (fun _ : Fin k => ())) (i : Fin n) :
    known (iid (typed v w L).model.prior n)
      (atRow (typed v w L).model (Sockets.full Bool k n) e i) = m * log 2 := by
  rw [atRow,known_pull]
  change known _ (stack fun j => hard (atCheck w j)) = _
  rw [known_stack (by norm_num : (1:ℝ) ≤ 2) (fun j => (hard_block _).toChan)]
  simp only [hard_known,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem accounting (e : Design n (fun _ : Fin k => ())) :
    let p := iid (typed v w L).model.prior n
    remaining p (net v w L e) = n*shift m L + gain (net v w L e) p := by
  have hc := (rate_obs_ok v w L hL n).both (checks_ok v w L e)
  dsimp only
  rw [show net v w L e = rateObs v w L n ⋆ₛ checks v w L e from rfl,hc.site_entropy,known_both (rate_obs_ok v w L hL n) (checks_ok v w L e)]
  have he : entropy (iid (typed v w L).model.prior n) = n*(d * entropy fair) := by
    change entropy (joint fun _ : Fin n => joint fun _ : Fin d => fair) = _
    simp only [entropy_joint,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he,rateObs,checks,known_stack (D:=observed (n:=n) (typed v w L).model) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (fun i => (testRow_chan (by norm_num) hL).lift_map (fun z : Words n d => z i)),
    known_stack (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (row_ok v w L e)]
  simp only [local_cost v w L hL,row_cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold shift
  ring
end Repeated
end Codes.Density
