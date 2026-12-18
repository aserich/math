module
public import Bethe.Channel

@[expose] public section
namespace Bethe
noncomputable section
open Real Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem Dist.support_cross (p r : Dist X) (hr : ∀ x, 0 < p x → 0 < r x) :
    p.H ≤ p.E (fun x => -log (r x)) := by
  suffices p.H ≤ p.E (fun x => -log (r x)) + (∑ x, r x) - ∑ x, p x by simpa using this
  simp only [Dist.H,Dist.E,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rcases (p.nn x).eq_or_lt with h|h
  · simp [← h,negMulLog,r.nn]
  have ht := log_le_sub_one_of_pos (div_pos (hr x h) h)
  rw [log_div (hr x h).ne' h.ne'] at ht
  have hh := mul_le_mul_of_nonneg_right ht h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hh
  unfold negMulLog
  linarith

theorem Dist.support_eq (p : Dist X) {f g : X → ℝ} (h : ∀ i, 0 < p i → f i = g i) :
    p.E f = p.E g := by
  apply sum_congr rfl
  intro i _
  rcases (p.nn i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul,zero_mul]
  exact congrArg _ (h i hi)

/-- Boolean true is the distinguished state. -/
def mass (x : ℝ) (a : Bool) : ℝ := if a then x else 1-x
def mean (x : ℝ) (f : Bool → ℝ) := x*f true + (1-x)*f false
def h (x : ℝ) := negMulLog x + negMulLog (1-x)
def site (c b x : ℝ) := h x + b*x + (1-x)*log c

variable {x y c w u v : ℝ}

@[simp] theorem mass_true : mass x true = x := rfl
@[simp] theorem mass_false : mass x false = 1-x := rfl
theorem mass_nn (hx : UnitProb x) (a : Bool) : 0 ≤ mass x a := by
  cases a; exact sub_nonneg.mpr hx.2; exact hx.1

def coin (x : ℝ) (hx : UnitProb x) : Dist Bool :=
  ⟨mass x,mass_nn hx,by rw [Fintype.sum_bool]; simp⟩

theorem mean_eq (x : ℝ) (f : Bool → ℝ) : (∑ a, mass x a * f a) = mean x f := by
  rw [Fintype.sum_bool]; rfl

theorem h_eq (x : ℝ) : h x = mean x (fun a => -log (mass x a)) := by
  simp [h,mean,negMulLog];ring

theorem site_bound (hc : 0 < c) (b : ℝ) (hx : UnitProb x) :
    site c b x ≤ log (exp b+c) := by
  let v (a : Bool) := if a then b else log c
  have he := variational v (coin x hx)
  have hh : (coin x hx).H = h x := by rw [Dist.H,Fintype.sum_bool]; rfl
  have hp : partition v = exp b+c := by simp [partition,v,exp_log hc]
  have hm : (coin x hx).E v = mean x v := mean_eq _ _
  rw [hh,hp,hm] at he
  simp only [mean,v,ite_true,Bool.false_eq_true,ite_false] at he
  unfold site; linarith

/-- Coupling of two binary laws, specified through all one-variable tests. -/
structure Coupled (x y : ℝ) (ρ : Dist (Bool × Bool)) : Prop where
  left : ∀ f, ρ.E (fun z => f z.1) = mean x f
  right : ∀ f, ρ.E (fun z => f z.2) = mean y f

theorem independent (hx : UnitProb x) (hy : UnitProb y) :
    Coupled x y ((coin x hx).prod (coin y hy)) := by
  constructor
  · intro f
    rw [Dist.prod_E]; simp only [Dist.const]; exact mean_eq x f
  intro f
  rw [Dist.prod_E]; simp only [Dist.const]; exact mean_eq y f

theorem Coupled.left_support {ρ : Dist (Bool × Bool)} (hp : Coupled x y ρ)
    (z : Bool × Bool) (hz : 0 < ρ z) : 0 < mass x z.1 := by
  let f (a : Bool) : ℝ := if a = z.1 then 1 else 0
  have he : mean x f = mass x z.1 := by rw [← mean_eq];simp [f]
  rw [← he,← hp.left]
  simp only [Dist.E]
  exact sum_pos' (fun a _ => mul_nonneg (ρ.nn a) (by unfold f; split <;> norm_num))
    ⟨z,mem_univ _,by simpa [f] using hz⟩

theorem Coupled.right_support {ρ : Dist (Bool × Bool)} (hp : Coupled x y ρ)
    (z : Bool × Bool) (hz : 0 < ρ z) : 0 < mass y z.2 := by
  let f (a : Bool) : ℝ := if a = z.2 then 1 else 0
  have he : mean y f = mass y z.2 := by rw [← mean_eq];simp [f]
  rw [← he,← hp.right]
  simp only [Dist.E]
  exact sum_pos' (fun a _ => mul_nonneg (ρ.nn a) (by unfold f; split <;> norm_num))
    ⟨z,mem_univ _,by simpa [f] using hz⟩

def W (c w : ℝ) (z : Bool × Bool) :=
  if z.1 = z.2 then (if z.1 then 1+w else 1+w/c) else (1:ℝ)

theorem W_pos (hc : 0 < c) (hw : 0 ≤ w) (z : Bool × Bool) : 0 < W c w z := by
  unfold W; split_ifs <;> positivity

def edgeTerm (c w x y : ℝ) (ρ : Dist (Bool × Bool)) :=
  ρ.E (fun z => log (W c w z)) + ρ.H - h x - h y

def edgeValues (c w x y : ℝ) :=
  {r | ∃ ρ : Dist (Bool × Bool), Coupled x y ρ ∧ edgeTerm c w x y ρ = r}

def L (c w x y : ℝ) := sSup (edgeValues c w x y)
def K (c w x y : ℝ) := L c w x y - log (1+w)

theorem values_ne (c w : ℝ) (hx : UnitProb x) (hy : UnitProb y) :
    (edgeValues c w x y).Nonempty := ⟨_,_,independent hx hy,rfl⟩

end
end Bethe
