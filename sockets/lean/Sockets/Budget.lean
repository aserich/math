module
public import Sockets.Base

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable [DecidableEq Y]

theorem Ready.nn (l : Ready M tag b) : 0 ≤ roof k b := zero_le_one.trans l.top

theorem erase_stack {D : Fin d → Rate S} (hb : 1 ≤ b) (h : ∀ i, Block (D i) b) :
    Change (stack D) skipObs (d*(2*b)) := by
  have he := change_stack hb h (E := vacant S d) (fun _ => blank hb)
    (c := fun _ => 2*b) (fun i => Change.erase (h i))
  simpa only [stack_blank,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he

theorem Ready.cost_le (l : Ready M tag b) (v : Legal A b) (e : Design n tag) :
    gain (network M A e) (iid M.prior n) ≤ n * (4*roof k b) := by
  have h := (erase_stack l.top l.site).times (erase_stack l.top (l.row v e))
    (stack_block l.top l.site) (blank (b := 1) le_rfl) (stack_block l.top (l.row v e))
  rw [skip_together] at h
  have he := (abs_le.mp (h.gain (l.net v e) (blank (b := 1) le_rfl) (iid M.prior n))).2
  rw [gain_skip] at he
  unfold network
  linarith

theorem Ready.total_le (l : Ready M tag b) (v : Legal A b) :
    totalGain M tag A ≤ n * (4*roof k b) :=
  ((wireLaw n tag).mono (l.cost_le v)).trans_eq (Dist.const _ _)

variable [Nonempty S] [NeZero n] [NeZero N]

theorem Ready.pin_nn (l : Ready M tag b) (v : Legal A b) (N : ℕ) [NeZero N] :
    0 ≤ pinTotal M tag A N :=
  grid_nonneg fun j _ => (wireLaw n tag).nonneg fun e => ((l.net v e).pin j).gain_nn _

theorem Ready.pin_cost (l : Ready M tag b) (v : Legal A b) (N : ℕ) [NeZero N] :
    pinTotal M tag A N ≤ totalGain M tag A + N * (2*roof k b) := by
  refine grid_bound fun j hj => ?_
  have h (e : Design n tag) : instanceGain M A j e ≤
      gain (network M A e) (iid M.prior n) + N * (2*roof k b) := by
    have hc := (erase_stack (d := j) l.top (fun _ => l.pin)).pre (l.net v e)
    rw [together_skip] at hc
    exact sub_le_iff_le_add'.mp ((abs_le.mp (hc.gain ((l.net v e).pin j) (l.net v e)
      (iid M.prior n))).2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
        (mul_nonneg (by norm_num) l.nn)))
  exact ((wireLaw n tag).mono h).trans_eq (by rw [Dist.add,Dist.const];rfl)

theorem Ready.pinned_growth (l : Ready M tag b) (v : Legal A b) (hN : N ≤ n) :
    pinTotal M tag A N ≤ n * (6*roof k b) := by
  refine (l.pin_cost v N).trans ?_
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) l.nn
  linarith [l.total_le v]

variable [Fintype Q] {x : Exposure Q k} {μ : Fin k → Trial Q}

omit [Nonempty S] [NeZero n] [NeZero N] [DecidableEq Y] in
theorem Sound.J_le (l : Sound M b) (u : Allowed x b) (μ : Fin k → Trial Q)
    (hc : ∀ y ∈ Set.Icc (0:ℝ) (roof k b), phi y ≤ C) :
    J M x μ ≤ 2*C := by
  have h₁ := l.loc.both (stack_chan l.ge (l.receive_chan u μ))
  rw [← pow_succ'] at h₁
  have hx : F M (sent M x μ) ≤ C := h₁.gain_le hc _
  have hh := H_bounds (l.fac.grow (roof_ge k l.ge)) hc μ
  have hv := mul_le_of_le_one_left hh.1 u.time.2
  unfold J
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mul_nonneg u.time.1 hh.1),hh.2]

omit [Nonempty S] [NeZero n] [NeZero N] [DecidableEq Y] in
theorem Sound.J_ge (l : Sound M b) (u : Allowed x b) (μ : Fin k → Trial Q)
    (hc : ∀ y ∈ Set.Icc (0:ℝ) (roof k b), phi y ≤ C) :
    -(k:ℝ)*C ≤ J M x μ := by
  have hx : 0 ≤ F M (sent M x μ) :=
    (l.loc.both (stack_chan l.ge (l.receive_chan u μ))).gain_nn _
  have hh := H_bounds (l.fac.grow (roof_ge k l.ge)) hc μ
  have hv := (mul_le_of_le_one_left hh.1 u.time.2).trans hh.2
  unfold J
  linarith [mul_nonneg u.time.1 hh.1,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) k)]

end
end Sockets

