module

public import OddSpin.HjScalar

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

def normal := gaussianReal 0 1
instance : IsProbabilityMeasure normal := by unfold normal; infer_instance

def field (a x : ℝ) : ℝ := cosh (√(2*a)*x)
def jump (a x : ℝ) : ℝ := field a x - 1
def g (a : ℝ) : ℝ := a - ∫ x, log (field a x) ∂normal
def y (a : ℝ) := exp a - 1

theorem field_ge (a x : ℝ) : 1 ≤ field a x := one_le_cosh _
theorem jump_ge (a x : ℝ) : 0 ≤ jump a x := sub_nonneg.mpr (field_ge a x)
theorem field_pos (a x : ℝ) : 0 < field a x := lt_of_lt_of_le one_pos (field_ge a x)

structure Mean (f : ℝ → ℝ) (m : ℝ) : Prop where
  integ : Integrable f normal
  val : ∫ x, f x ∂normal = m

namespace Mean
variable {f h : ℝ → ℝ} {a b : ℝ}
theorem const (a : ℝ) : Mean (fun _ => a) a := ⟨integrable_const _,by simp⟩

theorem plus (hf : Mean f a) (hh : Mean h b) : Mean (fun x => f x+h x) (a+b) :=
  ⟨hf.integ.add hh.integ,by rw [integral_add hf.integ hh.integ,hf.val,hh.val]⟩

theorem minus (hf : Mean f a) (hh : Mean h b) : Mean (fun x => f x-h x) (a-b) :=
  ⟨hf.integ.sub hh.integ,by rw [integral_sub hf.integ hh.integ,hf.val,hh.val]⟩

theorem times (hf : Mean f a) (c : ℝ) : Mean (fun x => c*f x) (c*a) :=
  ⟨hf.integ.const_mul _,by rw [integral_const_mul,hf.val]⟩

theorem over (hf : Mean f a) (c : ℝ) : Mean (fun x => f x/c) (a/c) :=
  ⟨hf.integ.div_const _,by rw [integral_div,hf.val]⟩

theorem change (hf : Mean f a) (he : ∀ x, f x = h x) (hm : a = b) : Mean h b := by
  rwa [← funext he,← hm]

theorem le (hf : Mean f a) (hh : Mean h b) (he : ∀ x, f x ≤ h x) : a ≤ b := by
  rw [←hf.val,←hh.val]
  exact integral_mono hf.integ hh.integ he

theorem exp_linear (t : ℝ) : Mean (fun x => exp (t*x)) (exp (t^2/2)) := by
  constructor
  · exact integrable_exp_mul_gaussianReal _
  · have hh := congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) t
    simpa [mgf,normal] using hh

theorem hyp (t : ℝ) : Mean (fun x => cosh (t*x)) (exp (t^2/2)) := by
  refine (((exp_linear t).plus (exp_linear (-t))).over 2).change ?_ ?_
  · intro x
    rw [cosh_eq,neg_mul]
  · rw [neg_sq]
    ring

theorem mult {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Mean (fun x => cosh (n*(√(2*a)*x))) ((1+y a)^(n^2)) := by
  apply (hyp (n*√(2*a))).change
  · intro x
    rw [mul_assoc]
  · rw [mul_pow,sq_sqrt (by positivity),show 1+y a = exp a by unfold y;ring,
        ←Real.exp_nat_mul]
    push_cast
    congr 1;ring

theorem basic {a : ℝ} (ha : 0 ≤ a) : Mean (field a) (1+y a) := by
  unfold field
  simpa only [Nat.cast_one,one_mul,one_pow,pow_one] using mult ha 1

theorem first {a : ℝ} (ha : 0 ≤ a) : Mean (jump a) (y a) := by
  exact ((basic ha).minus (const 1)).change (fun _ => rfl) (by ring)
end Mean

def m2 (z : ℝ) := 3*z^2+2*z^3+z^4/2
def m3 (z : ℝ) := ((1+z)^9-6*(1+z)^4+15*(1+z)-10)/4
def m4 (z : ℝ) := ((1+z)^16-8*(1+z)^9+28*(1+z)^4-56*(1+z)+35)/8

namespace Mean
theorem double (x : ℝ) : cosh (2*x) = 2*cosh x^2-1 := by
  rw [cosh_two_mul]
  linarith [cosh_sq_sub_sinh_sq x]

theorem quadruple (x : ℝ) : cosh (4*x) = 8*cosh x^4-8*cosh x^2+1 := by
  rw [show 4*x=2*(2*x) by ring,double,double]
  ring

theorem second {a : ℝ} (ha : 0 ≤ a) :
    Mean (fun x => jump a x ^ 2) (m2 (y a)) := by
  refine ((((mult ha 2).minus ((basic ha).times 4)).plus (const 3)).over 2).change ?_ ?_
  · intro x
    norm_num only [Nat.cast_ofNat,jump,field,double]
    ring
  · unfold m2;norm_num;ring

theorem third {a : ℝ} (ha : 0 ≤ a) :
    Mean (fun x => jump a x ^ 3) (m3 (y a)) := by
  refine (((((mult ha 3).minus ((mult ha 2).times 6)).plus
    ((basic ha).times 15)).minus (const 10)).over 4).change ?_ ?_
  · intro x
    norm_num only [Nat.cast_ofNat,jump,field,double,cosh_three_mul]
    ring
  · unfold m3;norm_num

theorem fourth {a : ℝ} (ha : 0 ≤ a) :
    Mean (fun x => jump a x ^ 4) (m4 (y a)) := by
  refine ((((((mult ha 4).minus ((mult ha 3).times 8)).plus
    ((mult ha 2).times 28)).minus ((basic ha).times 56)).plus (const 35)).over 8).change ?_ ?_
  · intro x
    norm_num only [Nat.cast_ofNat,jump,field,double,cosh_three_mul,quadruple]
    ring
  · unfold m4;norm_num

theorem logfield {a : ℝ} (ha : 0 ≤ a) : Mean (fun x => log (field a x)) (a-g a) := by
  constructor
  · apply (first ha).integ.mono'
    · exact ((show Continuous (field a) by unfold field; fun_prop).log
        (fun x => (field_pos a x).ne')).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (field_ge a x))]
      exact Real.log_le_sub_one_of_pos (field_pos a x)
  · unfold g
    ring

theorem sandwich {a : ℝ} (ha : 0 ≤ a) :
    y a - m2 (y a)/2 + m3 (y a)/3 - m4 (y a)/4 ≤ a - g a ∧
    a - g a ≤ y a - m2 (y a)/2 + m3 (y a)/3 := by
  have hh := ((first ha).minus ((second ha).over 2)).plus ((third ha).over 3)
  constructor
  · apply (hh.minus ((fourth ha).over 4)).le (logfield ha)
    intro x
    simpa only [show 1+jump a x = field a x by unfold jump;ring] using log_four (jump_ge a x)
  · apply (logfield ha).le hh
    intro x
    simpa only [show 1+jump a x = field a x by unfold jump;ring] using log_three (jump_ge a x)
end Mean

end
end OddSpin.HJ

