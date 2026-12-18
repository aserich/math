module
public import Bethe.IsingMessages
public import Bethe.StarNormalizers

@[expose] public section
namespace Bethe.Ising
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Channel GW
variable {w v u : ℝ}

def factor (w a : ℝ) := cosh (J w) * (1+tau w * a)

theorem e_cosh (hw : 0 ≤ w) :
    exp (J w) * cosh (J w) = (2+w)/2 := by
  rw [cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add,add_neg_cancel,exp_zero,
    show J w + J w = log (1+w) by unfold J;ring,exp_log (by positivity)]
  ring

theorem scale (hw : 0 ≤ w) (a : ℝ) :
    exp (J w) * factor w a = 1+w*((1+a)/2) := by
  rw [factor,← mul_assoc,e_cosh hw,tau_eq hw]
  field_simp
  ring

theorem north (hw : 0 ≤ w) (u : ℝ) :
    plus w (spin 1 u) = exp (J w) * factor w (magnet u) := by
  rw [scale hw,magnet_spin,plus];ring

theorem south (hw : 0 ≤ w) (u : ℝ) :
    minus 1 w (spin 1 u) = exp (J w) * factor w (-magnet u) := by
  rw [scale hw,magnet_spin,minus];ring

theorem bond (hw : 0 ≤ w) (u v : ℝ) :
    pairLog 1 w u v = J w + log (factor w (magnet u * magnet v)) := by
  have he : M 1 w (spin 1 u) (spin 1 v) =
      exp (J w) * factor w (magnet u * magnet v) := by
    rw [scale hw,magnet_spin,magnet_spin,M,same];ring
  have hp := Channel.pos one_pos hw (spin_unit one_pos u) (spin_unit one_pos v)
  rw [he] at hp
  have hf := pos_of_mul_pos_right hp (exp_pos _).le
  rw [pair_eq one_pos,he,log_mul (exp_pos _).ne' hf.ne',log_exp]

variable {T : Tree} {W : ℝ} {x : T.V → ℝ} {u m : T.V → ℕ → ℝ}

def vertex (T : Tree) (m : T.V → ℕ → ℝ) (v : T.V) :=
  log (∑ a : Bool, exp (T.b v / 2 * sign a) *
    ∏ i ∈ T.ports v, factor (T.w v i) (sign a * T.flip m v i))

def edge (T : Tree) (m : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  log (factor (T.w v i) (m v i * T.flip m v i))
def coupling (T : Tree) (v : T.V) (i : ℕ) := J (T.w v i)

theorem root_algebra {b s p n : ℝ} (hp : 0 < p) (hn : 0 < n) :
    log (exp b * (exp s*p) + exp s*n) =
      log (exp (b/2) * p + exp (-(b/2)) * n) + b/2 + s := by
  have he : exp b * (exp s*p) + exp s*n =
      (exp (b/2)*p + exp (-(b/2))*n) * exp (b/2)*exp s := by
    rw [add_mul,mul_right_comm (exp (b/2)),mul_right_comm (exp (-(b/2))),← exp_add,← exp_add,
      add_halves,neg_add_cancel,exp_zero];ring
  rw [he,log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_exp]

theorem root (T : Tree) (u : T.V → ℕ → ℝ) (v : T.V) :
    T.rootLog 1 u v = vertex T (convertMsg u) v + T.b v / 2 + T.star (coupling T) v := by
  have hp (i : ℕ) := north (T.hw v i) (T.flip u v i)
  have hn (i : ℕ) := south (T.hw v i) (T.flip u v i)
  simp only [Tree.rootLog,hp,hn,one_mul,prod_mul_distrib,← Real.exp_sum,
    vertex,Fintype.sum_bool,sign,neg_mul,mul_neg,mul_one,Tree.star,coupling]
  change log _ = log (exp (T.b v / 2) *
    (∏ i ∈ T.ports v, factor (T.w v i) (magnet (T.flip u v i))) + exp (-(T.b v / 2)) *
    (∏ i ∈ T.ports v, factor (T.w v i) (-magnet (T.flip u v i)))) + _ + _
  apply root_algebra
  · apply prod_pos
    intro i _
    have h := plus_pos (T.hw v i) (spin_unit one_pos (T.flip u v i))
    rw [hp i] at h
    exact pos_of_mul_pos_right h (exp_pos _).le
  apply prod_pos
  intro i _
  have h := minus_pos one_pos (T.hw v i) (spin_unit one_pos (T.flip u v i))
  rw [hn i] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem pair (T : Tree) (u : T.V → ℕ → ℝ) (v : T.V) :
    T.star (T.pairTerm 1 u) v = T.star (coupling T) v + T.star (edge T (convertMsg u)) v := by
  rw [Tree.star,Tree.star,Tree.star,← sum_add_distrib]
  exact sum_congr rfl fun i _ => bond (T.hw v i) (u v i) (T.flip u v i)

end
end Bethe.Ising
