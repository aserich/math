module
public import RowLP.Integer
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace RowLP.Finite
open MultiView.Many MultiView.Many.Finite
variable {V D : Type*} [Fintype V] [LinearOrder V] [Fintype D]


/-- One sign bit and enough magnitude bits for all data at this size. -/
def factor (k ν : ℕ) := 10*(ν+1)*(4*k+5)^3
def constant (k ν : ℕ) := (ν+1)*factor k ν ^ 3
def bits (k ν n d : ℕ) :=
  1 + (Nat.log 2 (constant k ν) + 1 + (Nat.log 2 (2+n*d)+1)*17)

theorem power_bound (k ν n d : ℕ) :
    constant k ν * (2+n*d)^17 < 2 ^ (bits k ν n d - 1) := by
  have hc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (constant k ν)
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+n*d)
  rw [bits,Nat.add_sub_cancel_left,pow_add,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le hc (Nat.pow_le_pow_left he.le _) (by positivity)

theorem bits_log (k ν n d : ℕ) :
    bits k ν n d ≤ (36+Nat.log 2 (constant k ν)) * Nat.log 2 (2+n*d) := by
  have ht : 1 ≤ Nat.log 2 (2+n*d) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hm := Nat.mul_le_mul_left (Nat.log 2 (constant k ν)) ht
  unfold bits
  rw [add_mul 36]
  omega

omit [LinearOrder V] in
theorem clip_bound [Nonempty D] {n : ℕ} (hn : 0 < n) :
    bound V D n + 1 ≤ (4*Fintype.card V+5)*(2+n*Fintype.card D) := by
  have hd := Fintype.card_pos (α:=D)
  have h : n ≤ n * Fintype.card D := Nat.le_mul_of_pos_right _ hd
  simp only [bound,radius,Input,Fintype.card_prod,Fintype.card_fin]
  nlinarith

theorem poly_bound [Nonempty D] {n : ℕ} (hn : 0 < n) :
    let k := Fintype.card V
    let d := Fintype.card D
    let ν := Fintype.card (Edge V)
    let m := bound V D n
    scale V D m * (m+1) ≤ constant k ν * (2+n*d)^17 ∧
    limit V D m ≤ constant k ν * (2+n*d)^17 := by
  intro k d ν m
  let a := 2+n*d
  have ha : 1 ≤ a := by unfold a;omega
  have hd : d+1 ≤ a := by have := Nat.le_mul_of_pos_left d hn;unfold a;omega
  have hb : m+1 ≤ (4*k+5)*a := clip_bound hn
  have hw : scale V D m * (m+1) ≤ factor k ν * a^5 := by
    change 10*(ν+1)*(d+1)^2*(m+1)^2*(m+1) ≤ _
    calc
      _ ≤ 10*(ν+1)*a^2*((4*k+5)*a)^2*((4*k+5)*a) := by gcongr
      _ = factor k ν * a^5 := by unfold factor;ring
  constructor
  · apply hw.trans
    have hc : factor k ν ≤ constant k ν := by
      unfold constant
      exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega))
    change _ ≤ constant k ν * a^17
    gcongr; omega
  · change ν*d^2*(scale V D m*(m+1))^3 ≤ _
    calc
      _ ≤ (ν+1)*a^2*(factor k ν * a^5)^3 := by gcongr <;> omega
      _ = constant k ν * a^17 := by unfold constant;ring


/-- Bounds for the transmitted integers and every objective coefficient, including the sign. -/
theorem signed_bits [Nonempty D] {n : ℕ} (hn : 0 < n)
    (R : Edge V → Matrix D D ℝ) (Y : Coord V (Fin n) D → ℝ) :
    let k := Fintype.card V
    let d := Fintype.card D
    let ν := Fintype.card (Edge V)
    let m := bound V D n
    let z := encode m R Y
    ∃ b : ℕ, b ≤ (36 + Nat.log 2 (constant k ν)) * Nat.log 2 (2+n*d) ∧
      (∀ p i j, |z.covariance p i j| < (2:ℤ)^(b-1)) ∧
      (∀ t, |z.observations t| < (2:ℤ)^(b-1)) ∧
      (∀ e, |rawWeight z e| < (2:ℤ)^(b-1)) := by
  intro k d ν m z
  have hw := poly_bound (V:=V) (D:=D) hn
  have hp := power_bound k ν n d
  have hr := record_bounds R Y m
  have he : (scale V D m:ℤ)*(m+1) < (2:ℤ)^(bits k ν n d-1) := by
    exact_mod_cast hw.1.trans_lt hp
  have hi : (limit V D m:ℤ) < (2:ℤ)^(bits k ν n d-1) := by
    exact_mod_cast hw.2.trans_lt hp
  exact ⟨_,bits_log k ν n d,fun p i j => (hr.1 p i j).trans_lt he,
    fun t => (hr.2.1 t).trans_lt he, fun e => (hr.2.2 e).trans_lt hi⟩


theorem three_tenths {I : Type*} (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ)
    {m : ℕ} (hr : ∀ p d e, |R p d e| ≤ m) (hy : ∀ j, |Y j| ≤ m)
    (e : Tuple V I) :
    let N := scale V D m
    let z := encode m R Y
    |linear (decodePairs N z) (decodeRows N z) e - linear R Y e| < 3/10 := by
  have hh := sum_error _ _ _ (fun p => raw_error R Y (scale_pos V D m) hr hy (entry e p))
  refine hh.trans_lt ?_
  have hp : 0 < (scale V D m:ℝ) := by exact_mod_cast scale_pos V D m
  field_simp
  simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h : (Fintype.card (Edge V):ℝ)*(Fintype.card D:ℝ)^2*((m:ℝ)+1)^2 <
      ((Fintype.card (Edge V):ℝ)+1)*((Fintype.card D:ℝ)+1)^2*((m:ℝ)+1)^2 := by
    gcongr <;> norm_num
  linarith only [h]


theorem number_pairs : Fintype.card (Edge V) = (Fintype.card V).choose 2 := by
  unfold Edge
  rw [Fintype.card_subtype]
  simpa using Finset.card_product_filter_lt (s:= (Finset.univ : Finset V))

