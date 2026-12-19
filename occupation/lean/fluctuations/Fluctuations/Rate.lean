module
public import Fluctuations.Mixed

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

def envelope (d k h : ℕ) := (√(((k:ℝ)-1)/(k-d:ℝ))) / budget d k h
def ratio (d k : ℕ) := ((d:ℝ)-1)/(k-1:ℝ)
def speed (d k : ℕ) := √(ratio d k)

theorem speed_mem (hd : 2 ≤ d) (hk : d < k) :
    0 < speed d k ∧ speed d k < 1 := by
  have ha : (1:ℝ) < d := by exact_mod_cast hd
  have hb : (d:ℝ) < k := by exact_mod_cast hk
  have hp : (0:ℝ) < k-1 := by linarith
  have hx : 0 < ratio d k := div_pos (by linarith) hp
  have hu : ratio d k < 1 := (div_lt_one hp).mpr (by linarith)
  exact ⟨sqrt_pos.mpr hx,by rw [speed,sqrt_lt' (by norm_num : (0:ℝ)<1)];simpa⟩

theorem unit_bound (hd : 2 ≤ d) (hk : d < k) (h L : ℕ) :
    sqSignal k (h+L+1) * intensity d k 1 (h+L+1) ≤ (speed d k ^ L)^2 := by
  have ha : (1:ℝ) < d := by exact_mod_cast hd
  have hb : (d:ℝ) < k := by exact_mod_cast hk
  have hp : (0:ℝ) < k-1 := by linarith
  have hx : 0 < ratio d k := div_pos (by linarith) hp
  have hu : ratio d k < 1 := (div_lt_one hp).mpr (by linarith)
  rw [intensity_sq (by omega), speed, ← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt hx.le]
  have hi : 1 ≤ ((↑(h+L+1:ℕ)):ℝ) := by exact_mod_cast Nat.succ_pos _
  change (1/2:ℝ)*(ratio d k ^(h+L+1)/_) ≤ _
  refine (mul_le_of_le_one_left (by positivity) (by norm_num : (1/2:ℝ) ≤ 1)).trans ?_
  exact (div_le_self (by positivity) hi).trans
    (pow_le_pow_of_le_one hx.le hu.le (by omega))

theorem square_tendsto (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ) :
    Tendsto (norm2 d (r+s) h) atTop (𝓝 (envelope d (r+s) h)) := by
  simpa only [envelope,Nat.cast_add,secondLimit] using norm2_limit P sub h

theorem ceiling (P : Params r s d) (sub : (d:ℝ) < critical r s) (h L : ℕ) :
    norm2 d (r+s) h L ≤ envelope d (r+s) h :=
  (norm2_mono P.hk P.hd2 h).ge_of_tendsto (square_tendsto P sub h) L

theorem gain_le (P : Params r s d) (sub : (d:ℝ) < critical r s) (h L : ℕ) :
    norm2 d (r+s) h (L+1) - norm2 d (r+s) h L ≤
    envelope d (r+s) h * (speed d (r+s)^L)^2 := by
  let v := sqSignal (r+s) (h+L+1) * intensity d (r+s) 1 (h+L+1)
  have he : norm2 d (r+s) h (L+1) * exp (-v) = norm2 d (r+s) h L := by
    rw [norm2_step, mul_assoc,← exp_add]
    simp [v]
  have hh := add_one_le_exp (-v)
  have hp : 0 < norm2 d (r+s) h (L+1) := exp_pos _
  have hx := mul_le_mul_of_nonneg_left hh hp.le
  rw [he] at hx
  refine le_trans (b:=norm2 d (r+s) h (L+1) * v) (by linarith only [hx]) ?_
  exact mul_le_mul (ceiling P sub h _) (unit_bound P.hd2 (P.lt_k sub) h L)
    (mul_nonneg (sq_nonneg _) (intensity_nn P.hd2 P.hk _)) (hp.le.trans (ceiling P sub h _))

end
end Occupy.Product
