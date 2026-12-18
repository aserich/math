import SwitchCount
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


theorem one_step (tag : Fin k → Y) (A : Finset (Pair n k)) (p : Pair n k)
    (hn : 2*(k*k)+4*k+1 ≤ n) :
    exp (-(4*k:ℝ)/n) * (avoid tag A).card ≤ ((avoid tag (insert p A)).card:ℝ) := by
  let g := ((avoid tag A).card:ℝ)
  let h := ((avoid tag (insert p A)).card:ℝ)
  have hh : avoid tag (insert p A) ⊆ avoid tag A := fun e he =>
    (member e A).mpr fun q hq => (member e _).mp he q (mem_insert_of_mem hq)
  have hm := card_le_card hh
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : (g-h)*(n-(k:ℝ)*k) ≤ g*k := by
    have hu := Nat.cast_le (α:=ℝ) |>.mpr (bad_bound tag A p)
    rw [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_sub (show k*k ≤ n by omega),
      Nat.cast_mul,Nat.cast_mul] at hu
    exact hu
  have hb : 2*((k:ℝ)*k)+4*k+1 ≤ n := by exact_mod_cast hn
  have hgh : 0 ≤ g-h := sub_nonneg.mpr (by unfold g h; exact_mod_cast hm)
  have he : g ≤ ((4*k:ℝ)/n + 1) * h := by
    rw [add_mul,div_mul_eq_mul_div,one_mul,← sub_le_iff_le_add,le_div_iff₀ hn0]
    linarith only [hx,mul_nonneg hgh (show 0 ≤ (n:ℝ)-2*((k:ℝ)*k)-4*k by linarith),
      mul_nonneg hgh (show 0 ≤ (k:ℝ) by positivity),show 0 ≤ h*(k:ℝ) by unfold h;positivity]
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact he.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (Nat.cast_nonneg _))

theorem positive (tag : Fin k → Y) (hn : 2*(k*k)+4*k+1 ≤ n) :
    exp (-4*(k:ℝ)^3) * Fintype.card (Design n tag) ≤
      ((avoid tag (univ : Finset (Pair n k))).card:ℝ) := by
  have h (A : Finset (Pair n k)) : exp (A.card * (-(4*k:ℝ)/n)) * Fintype.card (Design n tag)
      ≤ ((avoid tag A).card:ℝ) := by
    induction A using Finset.induction_on with
    | empty => simp [avoid]
    | @insert p A hp ih =>
      rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_comm
        (exp (A.card * _)),mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (one_step tag A p hn)
  have ht := h univ
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : ((univ : Finset (Pair n k)).card:ℝ) * (-(4*k:ℝ)/n) = -4*(k:ℝ)^3 := by
    simp only [Pair,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    field_simp
  rwa [he] at ht

variable {d m : ℕ}

def simple (tag : Fin k → Y) (v : Fin k → Fin d) (w : Fin k → Fin m) (n : ℕ) :=
  univ.filter (fun e : Design n tag => ∀ r : Fin n, ∀ i j : Fin k, w i = w j → i ≠ j →
    ((e.val (r,i)).1,v (e.val (r,i)).2) ≠ ((e.val (r,j)).1,v (e.val (r,j)).2))

theorem eventually_positive (tag : Fin k → Y) (v : Fin k → Fin d) (w : Fin k → Fin m) :
    ∀ᶠ n in atTop, exp (-4*(k:ℝ)^3) * Fintype.card (Design n tag) ≤
      ((simple tag v w n).card:ℝ) := by
  filter_upwards [eventually_ge_atTop (2*(k*k)+4*k+1)] with n hn
  apply (positive tag hn).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro r i j _ hij h
  exact (member e _).mp he (r,i,j) (mem_univ _) hij (Prod.mk.inj h).1
end Codes.Simple
