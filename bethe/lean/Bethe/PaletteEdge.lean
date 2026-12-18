module
public import Bethe.PaletteSplit

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Channel
variable {X : Type} [Fintype X] [DecidableEq X]
variable {c w x y u v : ℝ}

omit [Fintype X] [DecidableEq X] in
theorem signal_pos (hc : 0 < c) (hw : 0 ≤ w) (hv : UnitProb v) (i : Option X) :
    0 < signal c w v i :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hw (spread_nn hc hv i))

omit [Fintype X] [DecidableEq X] in
theorem log_signal (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (i : Option X)
    (hi : spread c u i ≠ 0) :
    log (spread c x i) + log (M c w u v) = log (spread c u i) + log (signal c w v i) := by
  have ht := (mul_ne_zero hi (signal_pos hc hw h.hv i).ne')
  rw [← response_id hc h] at ht
  rw [← log_mul (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht),response_id hc h,
    log_mul hi (signal_pos hc hw h.hv i).ne']

omit [Fintype X] in
theorem cell (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (i j : Option X) :
    negMulLog (table c w u v (i,j)) + table c w u v (i,j)*equal w (i,j) =
      table c w u v (i,j) * ((-log (spread c x i) + log (signal c w v i)) +
        (-log (spread c y j) + log (signal c w u j)) - log (M c w u v)) := by
  have hf : equal w (i,j) = log (factor w i j) := by simp [equal,factor,apply_ite log]
  by_cases hi : spread c u i = 0
  · simp [table,hi]
  by_cases hj : spread c v j = 0
  · simp [table,hj]
  have ha := log_signal hc hw h i hi
  have hb := log_signal hc hw h.flip j hj
  rw [Channel.symm c w v] at hb
  have hp : 0 < factor w i j := by unfold factor;split <;> positivity
  rw [hf,negMulLog,neg_mul,← mul_neg,← mul_add]
  congr 1
  rw [table,log_div (mul_ne_zero (mul_ne_zero hi hj) hp.ne') (Channel.pos hc hw h.hu h.hv).ne',
    log_mul (mul_ne_zero hi hj) hp.ne',log_mul hi hj]
  linarith

omit [DecidableEq X] in
theorem regroup (r : X × X → ℝ) (a b : X → ℝ) (s : ℝ) (ht : ∑ i, rows r i = 1) :
    ∑ z, r z * (a z.1 + b z.2 - s) = gain (rows r) a + gain (cols r) b - s := by
  have he : ∑ z, r z = 1 := by rw [Fintype.sum_prod_type];exact ht
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,he,one_mul]
  simp only [gain,Fintype.sum_prod_type,rows,cols,sum_mul]
  rw [sum_comm (f:=fun i j => r (i,j)*b j)]

omit [DecidableEq X] in
theorem gained (hc : 0 < c) (hd : (Fintype.card X:ℝ) = c) (hw : 0 ≤ w)
    (hv : UnitProb v) (x : ℝ) :
    gain (spread (X:=X) c x) (fun i => -log (spread c x i)+log (signal c w v i)) =
      ent (spread (X:=X) c x) + (log (minus c w v) + x*shift c w v) := by
  simp only [gain,mul_add,sum_add_distrib,ent,negMulLog,mul_neg,neg_mul]
  congr 1
  rw [shift_eq hc hw hv]
  simp [Fintype.sum_option,spread,signal,minus,plus,hd,mul_div_assoc]
  field_simp;ring

theorem edge_table (hc : 0 < c) (hd : (Fintype.card X:ℝ) = c) (hw : 0 ≤ w)
    (h : Fit c w x y u v) : edge w (table (X:=X) c w u v) = K c w x y := by
  have ht : ∑ i : Option X, rows (table c w u v) i = 1 := by
    rw [row_table hc hd hw h,spread_sum hc hd]
  rw [edge,K,Fit.exact_L hc hw h,ent,gain,← sum_add_distrib]
  simp_rw [cell hc hw h]
  rw [regroup _ (fun i => -log (spread c x i)+log (signal c w v i)) (fun j => -log (spread c y j)+log (signal c w u j)) (log (M c w u v)) ht,row_table hc hd hw h,col_table hc hd hw h,
    gained hc hd hw h.hv,gained hc hd hw h.hu]
  ring
end
end Bethe.PaletteCount
