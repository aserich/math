module
public import Planting.JointOrders

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

open Occupy.Planting
variable {r' s' : ℕ}

def pool (m d k : ℕ) := families (m*k/d) m d k

/-- Uniform choice of the hypergraph and spanning r-factor as a pair,
projected to the hypergraph only. -/
def planted (r : ℕ) (S : Finset (Family m)) (E : Family m → Prop) :=
  (∑ G ∈ S, if E G then factors r G else 0) / ∑ G ∈ S, factors r G

theorem planted_rw (r : ℕ) (S : Finset (Family m)) (E : Family m → Prop) :
    planted r S E = av S (fun G => if E G then rel r S G else 0) := by
  have he (G) : (if E G then rel r S G else 0) =
      (if E G then factors r G else 0) / av S (factors r) := by
    split <;> simp [rel]
  simp only [he,av_div]
  unfold planted av
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz]
  exact (div_div_div_cancel_right₀ (by exact_mod_cast hz : (S.card:ℝ) ≠ 0) _ _).symm

theorem rel_nn (r : ℕ) (S : Finset (Family m)) (E : Family m) : 0 ≤ rel r S E :=
  div_nonneg (Nat.cast_nonneg _) (av_nonneg fun _ _ => Nat.cast_nonneg _)

theorem rel_norm {S : Finset (Family m)} (hn : 0 < av S (factors r)) :
    av S (rel r S) = 1 := by
  unfold rel
  rw [av_div]
  exact div_self hn.ne'

theorem dual_small (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ m in orders r (r+s) d, prob (pool m d (r+s))
      (fun E => rel r (pool m d (r+s)) E ≤ t) < ε := by
  obtain ⟨t,ht,hu⟩ := Statement.small_scaled P sub (start d) keep
    (retain_tilt P) (mass_limit P) hε
  refine ⟨t,ht, along P (p:=fun n m => prob (families n m d (r+s)) (fun E =>
    rel r (families n m d (r+s)) E ≤ t) < ε) ?_⟩
  filter_upwards [hu] with X hx
  unfold rel
  rw [← average_eq X, ← events_eq X (fun z => z / av (keep X) (Z X) ≤ t)]
  exact hx

theorem dual_contiguous (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (E : ∀ m, Family m → Prop) :
    Tendsto (fun m => prob (pool m d (r+s)) (E m)) (orders r (r+s) d) (𝓝 0) ↔
      Tendsto (fun m => planted r (pool m d (r+s)) (E m)) (orders r (r+s) d) (𝓝 0) := by
  constructor
  · intro hn
    have hu := ((dual_second P sub).mul hn).sqrt
    rw [mul_zero,sqrt_zero] at hu
    refine squeeze_zero (fun m => ?_) (fun m => ?_) hu
    · rw [planted_rw]
      exact av_nonneg fun G _ => by split; exact rel_nn _ _ _; exact le_rfl
    let S := pool m d (r+s)
    let I := fun G => if E m G then (1:ℝ) else 0
    have he (G) : I G ^2 = I G := by unfold I; split <;> norm_num
    have hp : planted r S (E m) = av S (fun G => rel r S G * I G) := by
      rw [planted_rw]
      exact av_congr fun G _ => by by_cases h : E m G <;> simp [h,I]
    have z := av_cauchy S (rel r S) I
    simp only [he] at z
    rw [hp]
    exact le_sqrt_of_sq_le z
  intro hn
  refine rare (fun _ => prob_nn _ _) fun ε hε => ?_
  obtain ⟨t,ht,he⟩ := dual_small P sub (half_pos hε)
  have hu := hn.div_const t
  rw [zero_div] at hu
  filter_upwards [he, hu.eventually (gt_mem_nhds (half_pos hε))] with m hc hx
  refine lt_of_le_of_lt ?_ ((add_lt_add hc hx).trans_le (add_halves ε).le)
  rw [planted_rw,←av_div,prob,prob,←av_add]
  apply av_mono
  intro G _
  have hx' := div_nonneg (rel_nn r (pool m d (r+s)) G) ht.le
  split_ifs with he hg hg
  · exact le_add_of_nonneg_right hx'
  · simpa only [zero_add] using (one_le_div ht).mpr (le_of_not_ge hg)
  · simp
  · simp

end
end Occupy.Dual
