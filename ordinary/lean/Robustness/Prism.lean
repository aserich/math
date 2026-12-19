module

public import RowLP.Triangles

@[expose] public section

/-! The three views are the perfect matchings of a triangular prism. -/
namespace RowLP.Prism
open MultiView.Many Finset
open RowLP.Separation (hit triangle total)
noncomputable section

abbrev V := Fin 3
abbrev I := Fin 3
abbrev Column := Tuple V I

def three (a b c : I) (v : V) : I :=
  if v = 0 then a else if v = 1 then b else c

def star (k : Fin 6) : Column := match k with
  | 0 => three 2 0 0
  | 1 => three 0 2 0
  | 2 => three 0 0 2
  | 3 => three 2 1 1
  | 4 => three 1 2 1
  | 5 => three 1 1 2

def point (p : Item V I) : ℕ :=
  if ∃ k : Fin 6, star k p.1.val.1 = p.2.1 ∧ star k p.1.val.2 = p.2.2 then 1 else 0

def tally (e : Column) := ∑ p : Edge V, point (entry e p)
def W (p : Item V I) : ℝ := point p


def count (t : I) (e : Column) := hit 0 1 2 (MultiView.Many.diag t) e

theorem pair_sum (e : Column) : weight W e = (tally e:ℝ) := by simp [weight,W,tally]

theorem local_check : ∀ a b c : Fin 3, let e : Column := three a b c
    tally e ≤ 2 + count 0 e + count 1 e := by decide

theorem local_bound (e : Column) : weight W e ≤ 2 + (count 0 e:ℝ) + (count 1 e:ℝ) := by
  have he : three (e 0) (e 1) (e 2) = e := by funext i;fin_cases i <;> rfl
  have h := local_check (e 0) (e 1) (e 2)
  dsimp only at h
  rw [he] at h
  rw [pair_sum]
  exact_mod_cast h

theorem partition_upper {z : Column → ℝ} (h : Feasible z) : value (weight W) z ≤ 8 := by
  have ht := total (show Rows z from ⟨h.nonneg,h.rows⟩) 0
  have hh (t : I) : (∑ e, z e * (count t e:ℝ)) ≤ 1 :=
    triangle h 0 1 2 (MultiView.Many.diag t)
  have he := sum_le_sum (s:=univ) (fun e _ =>
    mul_le_mul_of_nonneg_left (local_bound e) (h.nonneg e))
  simp only [mul_add,sum_add_distrib,← sum_mul] at he
  norm_num [I] at ht
  unfold value
  linarith only [ht,hh 0,hh 1,he]

def fractional (e : Column) : ℝ := ∑ k : Fin 6, if star k = e then 1/2 else 0

theorem eval_fractional (f : Column → ℝ) :
    ∑ e, fractional e * f e = ∑ k, (1/2:ℝ) * f (star k) := by
  simp only [fractional,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem rows : Rows fractional := by
  constructor
  · intro e
    exact sum_nonneg fun k _ => by split <;> norm_num
  · intro v i
    have h := eval_fractional (fun e => if e v = i then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h]
    have hn : ∀ v : V, ∀ i : I, (∑ k, if star k v = i then (1:ℕ) else 0) = 2 := by decide
    have hr : (∑ k, if star k v = i then (1:ℝ) else 0) = 2 := by exact_mod_cast hn v i
    calc
      _ = (∑ k, if star k v = i then (1:ℝ) else 0)/2 := by
        simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]
      _ = 1 := by rw [hr]; norm_num

theorem attains : value (weight W) fractional = 9 := by
  have he : ∀ k, tally (star k) = 3 := by decide
  rw [value,eval_fractional]
  norm_num [pair_sum,he]


theorem max_three (e : Column) : tally e ≤ 3 := by
  have he : three (e 0) (e 1) (e 2) = e := by funext i;fin_cases i <;> rfl
  rw [← he]
  exact (by decide : ∀ a b c, tally (three a b c) ≤ 3) _ _ _

theorem row_upper {z : Column → ℝ} (h : Rows z) : value (weight W) z ≤ 9 := by
  have ht := total h 0
  norm_num [I] at ht
  calc
    _ ≤ ∑ e, z e * 3 := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (h.nonneg e)
      rw [pair_sum]
      exact_mod_cast max_three e
    _ = 9 := by rw [← sum_mul,ht];norm_num

end
end RowLP.Prism
