module
public import Bethe.PaletteUpper
public import Bethe.Maximum

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Channel
variable {X : Type} [Fintype X] [DecidableEq X]
variable {c b w x y u v : ℝ}

def spread (c x : ℝ) : Option X → ℝ
  | none => x
  | some _ => (1-x)/c

def factor (w : ℝ) (i j : Option X) := if i=j then 1+w else 1
def table (c w u v : ℝ) (z : Option X × Option X) :=
  spread c u z.1 * spread c v z.2 * factor w z.1 z.2 / M c w u v
def signal (c w u : ℝ) (i : Option X) := 1+w*spread c u i

omit [Fintype X] [DecidableEq X] in
theorem spread_nn (hc : 0 < c) (hx : UnitProb x) (i : Option X) : 0 ≤ spread c x i := by
  cases i
  · exact hx.1
  · exact div_nonneg (sub_nonneg.mpr hx.2) hc.le

omit [Fintype X] in
theorem table_nn (hc : 0 < c) (hw : 0 ≤ w) (hu : UnitProb u) (hv : UnitProb v)
    (z : Option X × Option X) : 0 ≤ table c w u v z :=
  div_nonneg (mul_nonneg (mul_nonneg (spread_nn hc hu _) (spread_nn hc hv _))
    (by unfold factor; split <;> positivity)) (Channel.pos hc hw hu hv).le

omit [DecidableEq X] in
theorem spread_sum (hc : 0 < c) (hd : (Fintype.card X:ℝ) = c) (x : ℝ) :
    ∑ i : Option X, spread c x i = 1 := by
  simp [Fintype.sum_option,spread,hd]
  field_simp;ring

omit [Fintype X] [DecidableEq X] in
theorem response_id (hc : 0 < c) (h : Fit c w x y u v) (i : Option X) :
    spread c x i * M c w u v = spread c u i * signal c w v i := by
  cases i
  · exact h.left
  · simp only [signal,spread]
    have he := h.left
    rw [Channel.split] at he ⊢
    unfold plus minus at *
    field_simp at *
    linarith

omit [Fintype X] in
theorem reverse (w c u v : ℝ) (i j : Option X) :
    table c w u v (i,j) = table c w v u (j,i) := by
  simp only [table,factor,eq_comm (a:=i),Channel.symm (x:=u) (y:=v)]
  ring

theorem row_table (hc : 0 < c) (hd : (Fintype.card X:ℝ) = c) (hw : 0 ≤ w)
    (h : Fit c w x y u v) : rows (table (X:=X) c w u v) = spread c x := by
  funext i
  have hf j : factor w i j = 1 + if i=j then w else 0 := by unfold factor;split <;> simp
  rw [rows]
  simp only [table,← sum_div]
  rw [div_eq_iff (Channel.pos hc hw h.hu h.hv).ne',response_id hc h]
  simp only [hf,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_eq,mem_univ,
    ite_true,← mul_sum,spread_sum hc hd,signal]
  ring

theorem col_table (hc : 0 < c) (hd : (Fintype.card X:ℝ) = c) (hw : 0 ≤ w)
    (h : Fit c w x y u v) : cols (table (X:=X) c w u v) = spread c y := by
  rw [← row_table hc hd hw h.flip]
  funext j
  exact sum_congr rfl fun i _ => reverse w c u v i j

theorem site_spread (hc : 0 < c) (hd : (Fintype.card X:ℝ) = c) (b x : ℝ) :
    site (none:Option X) b (spread c x) = Bethe.site c b x := by
  simp [site,Bethe.site,h,ent,gain,pin,Fintype.sum_option,spread,hd]
  by_cases hx : 1-x = 0
  · simp [hx]; ring
  unfold negMulLog
  rw [log_div hx hc.ne']
  field_simp;ring
end
end Bethe.PaletteCount
