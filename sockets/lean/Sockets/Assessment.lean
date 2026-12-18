module
public import Sockets.Fee

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

variable {Ψ : Tests Q k}

variable {T : Sheet Q k (n+1)} {hT : (free T).Nonempty} [NeZero N] {α₀ : ℝ}

def assess (M : Model S Q k) (hT : (free T).Nonempty) (Ψ : Tests Q k)
    (N : ℕ) (α₀ : ℝ) (e : Design (n+1) tag) :=
  grid N fun j => fee (iid M.prior (n+1)) (checkAt M hT Ψ e 0)
    α₀ (oldPins (network M T e) j)

theorem Ready.assess_mean (l : Ready M tag b) (v : Legal T b)
    (hT : (free T).Nonempty) (h : Balanced Ψ) (hc : 0 ≤ C)
    (hp : ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C) (hα : |α₀| ≤ 1) (N : ℕ) [NeZero N] :
    |α₀ * pinTotal M tag T N - (wireLaw (n+1) tag).E (assess M hT Ψ N α₀)| ≤
      N * ((4*Fintype.card S + 2*(k*C))/(n+1:ℝ)) := by
  let W := wireLaw (n+1) tag
  let f (e : Design (n+1) tag) := fee (iid M.prior (n+1)) (checkAt M hT Ψ e 0) α₀
  let L (e : Design (n+1) tag) := network M T e
  have he (j) : α₀ * W.E (instanceGain M T j) =
      W.E fun e => f e (pinsAt (L e) j) := by
    simp only [f,L,fee,W,Dist.sub,Dist.left]
    change _ = α₀ * W.E (instanceGain M T j) - meanCheck M tag hT Ψ j 0
    rw [l.centered v hT h,sub_zero]
  rw [pinTotal,← grid_left,show (wireLaw (n+1) tag).E (assess M hT Ψ N α₀) =
      grid N (fun j => W.E (fun e => f e (oldPins (L e) j))) from
      uni_grid W N (fun e j => f e (oldPins (L e) j)),← grid_sub,grid_fin]
  refine (uni N).abs_bound fun j => ?_
  rw [he,← Dist.sub]
  exact W.abs_bound fun e => ((l.net v e).fee_pins _ (h.check_ct M hT e 0)
    (fun q => check_bound M hT e 0 q hc hp) hα j).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) (by positivity))

theorem Ready.assess_swap (l : Ready M tag b) (v : Legal T b)
    (hT : (free T).Nonempty) (h : Balanced Ψ) (hc : 0 ≤ C)
    (hp : ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C) (hα : |α₀| ≤ 1) (N : ℕ) [NeZero N] :
    SwapBound (t := kind (n+1) tag) (assess M hT Ψ N α₀) (8*roof k b + 2*(k*C)) := by
  intro e z x y hxy
  unfold assess
  rw [← grid_sub,grid_fin]
  refine (uni N).abs_bound fun j => ?_
  have hD := ((disclosure_block S n).repeatN j).map (old (Q := S))
  have hg := l.net_swap v e z hxy
  have hw := (hg.times (Change.refl _) (l.net v _) (l.net v _) hD).gain
    ((l.net v _).times hD) ((l.net v _).times hD) (iid M.prior (n+1))
  rw [add_zero] at hw
  rw [fee,fee,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα).trans hw
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (av_bound _ (h.check_ct M hT _ 0)
    fun q => check_bound M hT _ 0 q hc hp) (av_bound _ (h.check_ct M hT _ 0)
    fun q => check_bound M hT _ 0 q hc hp))

end
end Sockets

