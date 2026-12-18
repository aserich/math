module
public import Profiles.Sequences

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {s : ℝ} [DecidableEq T]
variable {Z : Type} {L : Filter Z} {G H : Z → Experiment T Q b}
  {P : Population T Q b} {size : Z → ℝ} {hs : ∀ z, 0 < size z}
variable [Nonempty Q] [Fintype T]
variable {B : ℕ → Packet T Q b} {hb : ∀ n, (B n).active} {M : ℝ}

theorem enough (g : Approaches G hs L P)
    (e : ∀ n, (B n).pop P.ge (hb n) (scale_pos n) = P.rounded n)
    (hM : 0 < M) (h : ∀ l, 1 < M * P.left.quota l) :
    ∀ᶠ w : ℕ × Z in atTop.curry L, (expandSeq B M size w).small (G w.2) := by
  apply eventually_curry_iff.mpr
  refine .of_forall fun n => eventually_all.mpr fun l => ?_
  have hu := (Stock.quota_ct l).continuousAt.tendsto.comp g.left
  filter_upwards [hu.eventually (lt_mem_nhds (quota_bound e hM h n l))] with z hz
  change (count (B n).t l:ℝ) / (scale n + M) < ((G z).left (hs z)).quota l at hz
  rw [Experiment.tag_count] at hz
  change count ((B n).copies _).tag l ≤ _
  rw [Packet.count_copies]
  have hD := add_pos (scale_pos n) hM
  have hr := Nat.floor_le (div_nonneg (hs z).le hD.le)
  have hc := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (count (B n).t l))
  rw [div_mul_eq_mul_div,mul_comm (size z) _,← div_mul_eq_mul_div] at hc
  have hj := hc.trans (le_of_lt ((lt_div_iff₀ (hs z)).mp hz))
  rw [← Nat.cast_mul] at hj
  exact_mod_cast hj

omit [DecidableEq T] [Nonempty Q] [Fintype T] in
theorem grid_cost (q : Quantity) (hM : 0 < M) (h : Tendsto size L atTop) (hs : ∀ z, 0 < size z)
    {a : ℕ → ℝ} (hB : ∀ n, Tendsto (fun m => (B n).cost q m / m / scale n) atTop (𝓝 (a n)))
    (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun w : ℕ × Z => (expandSeq B M size w).cost q / size w.2)
      (atTop.curry L) (𝓝 c) := by
  have hu := two_limits (fun n => (hB n).comp (pieces_large hM h n)) ha
  have hl := hu.mul (pieces_ratio hM h hs)
  rw [mul_one] at hl
  apply hl.congr'
  refine eventually_curry_iff.mpr (.of_forall fun n => ?_)
  filter_upwards [(pieces_large hM h n).eventually (eventually_gt_atTop 0)] with z hz
  have hn := scale_pos n
  have hr : 0 < (pieces M size (n,z):ℝ) := by exact_mod_cast hz
  change (B n).cost q _ / _ / _ * _ = (B n).cost q (pieces M size (n,z)) / size z
  dsimp only
  field_simp

end
end Profiles

