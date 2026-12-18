module
public import Bethe.Information

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

variable {X : Type} [Fintype X] {p : ℝ}

omit [Fintype X] in
theorem cost_sum (hp : UnitProb p) (a b : X → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Finset X) :
    cost p (∑ i ∈ S, a i) (∑ i ∈ S, b i) ≤ ∑ i ∈ S, cost p (a i) (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx,sum_insert hx]
    exact (cost_add hp (ha _) (hb _) (sum_nonneg (fun i _ => ha i)) (sum_nonneg (fun i _ => hb i))).trans
      (add_le_add le_rfl ih)

def up (i : Bool) : ℝ := if i then 1 else 0

def Dist.yes (d : Dist X) (f : X → Bool) := d.E (fun i => up (f i))
theorem Dist.yes_unit (d : Dist X) (f : X → Bool) : UnitProb (d.yes f) :=
  d.bounds (fun _ => by unfold up; split <;> constructor <;> norm_num)

theorem Dist.yes_sum (d : Dist X) (f : X → Bool) :
    d.yes f = ∑ x ∈ univ.filter (fun x => f x = true), d x := by
  simp [yes,E,up,mul_ite,sum_filter]

theorem Dist.no_sum (d : Dist X) (f : X → Bool) :
    1 - d.yes f = ∑ x ∈ univ.filter (fun x => ¬ f x = true), d x := by
  rw [yes_sum,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not,one]

def Mix (p : ℝ) (d a b : Dist X) := ∀ x, d x = avg p (a x) (b x)
variable {d a b : Dist X}

theorem Mix.mean (h : Mix p d a b) (f : X → ℝ) : d.E f = avg p (a.E f) (b.E f) := by
  unfold Dist.E avg
  simp only [show ∀ x, d x = (1-p)*a x+p*b x from h, add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum]

theorem Mix.entropy (h : Mix p d a b) :
    d.H - avg p a.H b.H = ∑ x, cost p (a x) (b x) := by
  unfold Dist.H cost
  unfold Mix at h
  simp only [h,avg,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib]

theorem Mix.gain_nn (hp : UnitProb p) (h : Mix p d a b) :
    0 ≤ d.H - avg p a.H b.H :=
  (h.entropy).trans_ge (sum_nonneg (fun _ _ => cost_nn hp (a.nn _) (b.nn _)))

/-- Data processing for any binary projection of a finite observation. -/
theorem Mix.data (hp : UnitProb p) (h : Mix p d a b) (f : X → Bool) :
    info p (a.yes f) (b.yes f) ≤ d.H - avg p a.H b.H := by
  rw [h.entropy,info_eq,a.no_sum,b.no_sum,a.yes_sum,b.yes_sum]
  exact (add_le_add (cost_sum hp a b a.nn b.nn _) (cost_sum hp a b a.nn b.nn _)).trans_eq
    (sum_filter_add_sum_filter_not ..)

theorem h_nn {x : ℝ} (hx : UnitProb x) : 0 ≤ h x :=
  add_nonneg (negMulLog_nonneg hx.1 hx.2) (negMulLog_nonneg
    (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1))

theorem h_le {x : ℝ} (hx : UnitProb x) : h x ≤ log 2 := by
  have h1 := site_bound (c:=1) zero_lt_one 0 hx
  simpa [site,one_add_one_eq_two] using h1

theorem info_bit (p : ℝ) : info p 0 1 = h p := by simp [info,avg,h]

end
end Bethe
