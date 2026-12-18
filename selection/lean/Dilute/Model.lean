module
public import Selection.Checks

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

def prior : Dist Bool := Dist.uniform _
def W (a : ℝ) (z : Fin 2 → Bool) := if z 0 = z 1 then 1+a else 1-a
def mag (p : Dist Bool) := p true - p false
def mark (a x : ℝ) (c : Bool) := if c then 1+a*x else 1-a*x

variable {a t x : ℝ}
theorem fair (c : Bool) : prior c = 1/2 := by
  change (Fintype.card Bool : ℝ)⁻¹ = _
  simp

theorem total_one (p : Dist Bool) : p true + p false = 1 := by
  simpa [Fintype.sum_bool] using p.one

theorem mag_mem (p : Dist Bool) : |mag p| ≤ 1 := by
  unfold mag
  rw [abs_le]
  constructor <;> linarith [p.nn true,p.nn false,total_one p]

theorem bounded (ha : |a| ≤ 1) (z : Fin 2 → Bool) :
    W a z ∈ Set.Icc (0:ℝ) 2 := by
  rw [abs_le] at ha
  unfold W
  split <;> constructor <;> linarith [ha.1,ha.2]

theorem mark_ok (ha : |a| ≤ 1) (hx : |x| ≤ 1) :
    mark a x ∈ box Bool 0 2 := by
  have he : |a*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hx
  rw [abs_le] at he
  intro i
  cases i <;> simp only [mark, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;>
    linarith [he.1,he.2]

theorem pair_formula (F : (Fin 2 → Bool) → ℝ) (u : Fin 2 → Dist Bool) :
    multi F u = (u 0).E fun x => (u 1).E fun y => F ![x,y] := by
  rw [multi,← (finTwoArrowEquiv Bool).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two,Dist.E,mul_sum,← mul_assoc]
  rfl

theorem pair (a : ℝ) (u : Fin 2 → Dist Bool) :
    multi (W a) u = 1+a*mag (u 0)*mag (u 1) := by
  rw [pair_formula]
  norm_num [mag,Dist.E,Fintype.sum_bool,W]
  linear_combination ((u 1) true + (u 1) false) * total_one (u 0) + total_one (u 1)

theorem first (a : ℝ) (u : Fin 2 → Dist Bool) :
    slice (W a) u 0 = mark a (mag (u 1)) := by
  funext i
  cases i <;> norm_num [slice,pair,mark,mag,atom_apply]
  ring

theorem second (a : ℝ) (u : Fin 2 → Dist Bool) :
    slice (W a) u 1 = mark a (mag (u 0)) := by
  funext i
  cases i <;> norm_num [slice,pair,mark,mag,atom_apply]
  ring

theorem incoming (a t : ℝ) (μ : Trial Bool) (f : (Bool → ℝ) → ℝ) :
    messages t (W a) μ f = (2*t)*av μ (fun p => f (mark a (mag p))) := by
  simp [messages,Fin.sum_univ_two,batch,first,second,Fin.cons_zero]
  ring

theorem mark_ct (a : ℝ) : Continuous (mark a) := by
  apply continuous_pi
  intro i
  cases i <;> simp only [mark, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem mag_ct : Continuous mag :=
  (Dist.continuous_apply true).sub (Dist.continuous_apply false)

end
end Selection.Dilute
