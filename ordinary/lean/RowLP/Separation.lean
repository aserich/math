module

public import RowLP.Triangles

@[expose] public section

/-! Four views of three edges each. Two rows score one point when
their edges meet. The old partition constraints strictly reduce the
attainable value even for a sum of pair scores. -/

namespace RowLP.Separation
open MultiView.Many Finset
noncomputable section

abbrev V := Fin 4
abbrev I := Fin 3
abbrev RowChoice := Tuple V I

def four (a b c d : I) (v : V) : I :=
  if v = 0 then a else if v = 1 then b else if v = 2 then c else d

def starAt (k : Fin 6) : RowChoice := match k with
  | 0 => (four 0 0 0 0)
  | 1 => (four 0 1 1 1)
  | 2 => (four 1 0 1 2)
  | 3 => (four 1 2 2 1)
  | 4 => (four 2 2 0 2)
  | 5 => (four 2 1 2 0)

def point (p : Item V I) : ℕ :=
  if ∃ k : Fin 6, starAt k p.1.val.1 = p.2.1 ∧ starAt k p.1.val.2 = p.2.2 then 1 else 0

def tally (e : RowChoice) := ∑ p : Edge V, point (entry e p)
def W (p : Item V I) : ℝ := point p

def count (t : Fin 8) (e : RowChoice) : ℕ :=
  match t with
  | 0 => hit 0 1 2 (four 0 0 1 0) e
  | 1 => hit 0 1 3 (four 0 1 0 0) e
  | 2 => hit 1 2 3 (four 0 0 0 2) e
  | 3 => hit 0 2 3 (four 2 0 0 0) e
  | 4 => hit 0 2 3 (four 1 0 1 1) e
  | 5 => hit 1 2 3 (four 0 1 2 1) e
  | 6 => hit 0 1 3 (four 1 2 0 2) e
  | 7 => hit 0 1 2 (four 2 2 2 0) e

theorem pair_sum (e : RowChoice) : weight W e = (tally e:ℝ) := by simp [weight,W,tally]

theorem eight_bounds {z : RowChoice → ℝ} (h : Feasible z) (t : Fin 8) :
    (∑ e, z e * (count t e:ℝ)) ≤ 1 := by
  fin_cases t
  · exact triangle h 0 1 2 (four 0 0 1 0)
  · exact triangle h 0 1 3 (four 0 1 0 0)
  · exact triangle h 1 2 3 (four 0 0 0 2)
  · exact triangle h 0 2 3 (four 2 0 0 0)
  · exact triangle h 0 2 3 (four 1 0 1 1)
  · exact triangle h 1 2 3 (four 0 1 2 1)
  · exact triangle h 0 1 3 (four 1 2 0 2)
  · exact triangle h 0 1 2 (four 2 2 2 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem local_check : ∀ a b c d : Fin 3, let e : RowChoice := (four a b c d)
    2 * tally e ≤ 8 + ∑ t, count t e := by decide

theorem local_bound (e : RowChoice) : 2 * weight W e ≤ 8 + ∑ t, (count t e:ℝ) := by
  have he : ((four (e 0) (e 1) (e 2) (e 3)) : RowChoice) = e := by funext i; fin_cases i <;> rfl
  have h := local_check (e 0) (e 1) (e 2) (e 3)
  dsimp only at h
  rw [he] at h
  rw [pair_sum]
  exact_mod_cast h

theorem partition_upper {z : RowChoice → ℝ} (h : Feasible z) : value (weight W) z ≤ 16 := by
  have ht := total (show Rows z from ⟨h.nonneg,h.rows⟩) 0
  have h1 : 2 * value (weight W) z ≤ 8 * (∑ e, z e) +
      ∑ t, ∑ e, z e * (count t e:ℝ) := by
    rw [value,mul_sum,mul_sum,sum_comm (s := (univ : Finset (Fin 8))),← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (local_bound e) (h.nonneg e)]
  have h2 := sum_le_sum (s := (univ : Finset (Fin 8))) (fun t _ => eight_bounds h t)
  norm_num [I] at ht h2
  linarith only [ht,h1,h2]

def fractional (e : RowChoice) : ℝ := ∑ k : Fin 6, if starAt k = e then 1/2 else 0

theorem eval_fractional (f : RowChoice → ℝ) :
    ∑ e, fractional e * f e = ∑ k, (1/2:ℝ) * f (starAt k) := by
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
    have hn : ∀ v : V, ∀ i : I, (∑ k, if starAt k v = i then (1:ℕ) else 0) = 2 := by decide
    have hr : (∑ k, if starAt k v = i then (1:ℝ) else 0) = 2 := by exact_mod_cast hn v i
    calc
      _ = (∑ k, if starAt k v = i then (1:ℝ) else 0)/2 := by
        simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]
      _ = 1 := by rw [hr]; norm_num

theorem attains : value (weight W) fractional = 18 := by
  have he : ∀ k, tally (starAt k) = 6 := by decide
  rw [value,eval_fractional]
  norm_num [pair_sum,he]

theorem row_upper {z : RowChoice → ℝ} (h : Rows z) : value (weight W) z ≤ 18 := by
  have ht := total h 0
  norm_num [I] at ht
  calc
    _ ≤ ∑ e, z e * 6 := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (h.nonneg e)
      rw [pair_sum]
      have hk : Fintype.card (Edge V) = 6 := by decide
      have hh : tally e ≤ ∑ _p : Edge V, 1 := by
        apply sum_le_sum
        intro p _
        unfold point
        split <;> norm_num
      simp only [sum_const,card_univ,smul_eq_mul,mul_one,hk] at hh
      exact_mod_cast hh
    _ = 18 := by rw [← sum_mul,ht]; norm_num

theorem strict_separation :
    (∃ z, Rows z ∧ value (weight W) z = 18) ∧
    (∀ z, Rows z → value (weight W) z ≤ 18) ∧
    (∀ z, Feasible z → value (weight W) z ≤ 16) :=
  ⟨⟨_,rows,attains⟩, fun _ h => row_upper h, fun _ h => partition_upper h⟩

end
end RowLP.Separation
