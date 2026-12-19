module

public import Capacity.WindowMix
public import Capacity.LocalData
public import Capacity.SiteZ

/-! The half-line evolution. Natural subtraction clamps all nonpositive
positions to the single public position zero. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (w : ℕ) [NeZero w]

def follow (μ : ℕ → Messages ι) (z : ℕ) : Messages ι :=
  if z=0 then Htop ι else P.send Q (forth w (back w μ) z)

def wall : ℕ → ℕ → Messages ι
  | 0 => fun z ↦ if z=0 then Htop ι else Hbot ι
  | t+1 => P.follow Q w (wall t)

abbrev lefts (t : ℕ) := back w (P.wall Q w t)
abbrev replies (t : ℕ) := forth w (P.lefts Q w t)

@[simp] theorem public_site (t : ℕ) : P.wall Q w t 0 = Htop ι := by
  cases t <;> simp [wall,follow]

theorem private_update (t z : ℕ) (hz : 0 < z) :
    P.wall Q w (t+1) z = P.send Q (P.replies Q w t z) := by
  rw [wall,follow,ite_eq_right hz.ne']

theorem follow_mono : Monotone (P.follow Q w) := by
  intro μ ν h z
  unfold follow
  split
  · exact le_rfl
  exact P.send_mono Q (forth_mono w (back_mono w h) z)

theorem wall_time : Monotone (P.wall Q w) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero =>
    intro z
    by_cases hz : z=0
    · subst z;rw [public_site,public_site]
    rw [wall];dsimp only;rw [ite_eq_right hz]
    exact bot_le _
  | succ t ih => exact P.follow_mono Q w ih

theorem wall_space (t : ℕ) : Antitone (P.wall Q w t) := by
  induction t with
  | zero =>
    intro a b hab
    by_cases ha : a=0
    · subst a;rw [public_site];exact le_top _
    rw [wall];dsimp only;rw [ite_eq_right (show b ≠ 0 by omega),ite_eq_right ha]
  | succ t ih =>
    intro a b hab
    by_cases ha : a=0
    · subst a;rw [public_site];exact le_top _
    rw [private_update _ _ _ _ _ (show b > 0 by omega),private_update _ _ _ _ _ (by omega)]
    exact P.send_mono Q (forth_anti w (back_anti w ih) hab)

def tick (t z : ℕ) := P.E (P.wall Q w t z) - P.E (P.wall Q w (t+1) z)

theorem tick_nn (t z : ℕ) : 0 ≤ P.tick Q w t z :=
  sub_nonneg.mpr (P.E_anti (P.wall_time Q w (Nat.le_succ t) z))

def line (t : ℕ) : Profile (P.system Q) w where
  μ := P.wall Q w t
  x := P.lefts Q w t
  y := P.replies Q w t
  decμ := P.wall_space Q w t
  decx := back_anti w (P.wall_space Q w t)
  decy := forth_anti w (back_anti w (P.wall_space Q w t))
  τ := P.tick Q w t
  advance z := by
    rcases Nat.eq_zero_or_pos z with hz|hz
    · subst z
      exact Or.inl ⟨by rw [public_site]; exact le_top _,P.tick_nn Q w t 0⟩
    · right
      change P.wall Q w t z ≤ P.send Q (P.replies Q w t z) ∧
        P.E (P.wall Q w t z) - P.E (P.send Q (P.replies Q w t z)) ≤ P.tick Q w t z
      rw [← P.private_update Q w t z hz]
      exact ⟨P.wall_time Q w (Nat.le_succ _) _,le_rfl⟩
  avgx e z := P.average_prior w (fun j ↦ P.wall Q w t (z-j)) e
  avgy e z := P.average_gain w (fun j ↦ receive (P.lefts Q w t (z+j))) e

theorem lefts_public (t : ℕ) : Htop ι ≤ P.lefts Q w t 0 := by
  apply average_lower
  intro j
  rw [Nat.zero_sub,public_site]

theorem initial_cost (t : ℕ) : (P.line Q w t).cost 0 ≤ P.H₀ := by
  have he : P.V (P.lefts Q w t 0) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [Row.cost_perfect (P.lefts_public Q w t i),mul_zero]
  change P.R Q (P.replies Q w t 0) + P.V (P.lefts Q w t 0) -
    P.U (P.replies Q w t 0) (P.wall Q w t 0) ≤ _
  rw [he, add_zero]
  exact (sub_le_self _ (P.U_nn _ _)).trans (P.R_le _ _)

def a (t z : ℕ) := P.E (P.wall Q w t z) - P.E (P.lefts Q w t z)
def b (t z : ℕ) := P.E (P.replies Q w t z) - P.E (receive (P.lefts Q w t z))

theorem a_nn (t z : ℕ) : 0 ≤ P.a Q w t z :=
  sub_nonneg.mpr (P.E_anti (back_lower w (P.wall_space Q w t) z))
theorem b_nn (t z : ℕ) : 0 ≤ P.b Q w t z :=
  sub_nonneg.mpr (P.E_anti (forth_upper w (back_anti w (P.wall_space Q w t)) z))

def localData {δ : ℝ} (hm : P.Meets Q δ)
    {L : ℕ} (hL : 0 < L) (t z : ℕ) (hz : L ≤ z) :
    SiteData (ι:=ι) univ δ (P.a Q w t z) (P.b Q w t z)
      ((P.line Q w t).cost z - P.H₀) :=
  P.data Q hm (back_lower w (P.wall_space Q w t) z)
    (forth_upper w (back_anti w (P.wall_space Q w t)) z)
    (by rw [← P.private_update Q w t z (hL.trans_le hz)]
        exact P.wall_time Q w (Nat.le_succ _) _)

end Layout
end
end Capacity

