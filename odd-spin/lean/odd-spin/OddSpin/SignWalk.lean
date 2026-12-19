module
public import OddSpin.OneToss

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # A central limit bound uniform over a family of translates -/

variable {f u v w : ℝ → ℝ} {C h t : ℝ}

def walk (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => toss h (walk h f n)

lemma toss_bound {g : ℝ → ℝ} (hp : 0 ≤ C) (h₁ : ∀ x, |f x-g x| ≤ C*cosh x)
    (h x : ℝ) :
    |toss h f x-toss h g x| ≤ C*exp (h^2/2)*cosh x := by
  have hv := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq h)
    (show 0 ≤ C*cosh x from mul_nonneg hp (cosh_pos x).le)
  have h₂ := abs_le.mp (h₁ (x+h))
  have h₃ := abs_le.mp (h₁ (x+ -h))
  rw [cosh_add] at h₂ h₃
  rw [cosh_neg,sinh_neg] at h₃
  rw [toss,toss,abs_le]
  constructor <;> linarith

lemma Three.approx (hf : Three f u v w C) (hh : h ∈ Icc (0:ℝ) 1)
    (n : ℕ) (x : ℝ) :
    |walk h f n x-H (n*h^2) f x| ≤
      n*C*h^3*noiseCost*exp (n*h^2/2)*cosh x := by
  have hp := hf.nn
  have hc := noiseCost_nn
  have h₀ := hh.1
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, Nat.cast_succ,show (n+1:ℝ)*h^2=h^2+n*h^2 by ring,
        ← H_add_time (sq_nonneg _) (by positivity) hf.ef]
    have h₁ := toss_bound (by positivity) ih h x
    have h₂ := (hf.heat (show 0 ≤ n*h^2 by positivity)).compare hh x
    refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [add_div,exp_add]
    have hy := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ h^2/2))
      (show 0 ≤ C*exp (n*h^2/2)*cosh x*h^3*noiseCost from by
        have := cosh_pos x; positivity)
    linarith

lemma Three.clt (hf : Three f u v w C) (hh : h ∈ Icc (0:ℝ) 1)
    {n : ℕ} (he : (n:ℝ)*h^2=t) :
    |walk h f n 0 - H t f 0| ≤ t*C*noiseCost*exp (t/2)*h := by
  rw [←he]
  exact (hf.approx hh n 0).trans_eq (by rw [cosh_zero]; ring)

lemma walk_mul (a h : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walk h (fun y => a*f y) n x = a*walk h f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [walk,walk,toss,toss,ih,ih]; ring

lemma walk_add (h : ℝ) (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walk h (fun y => f y+g y) n x = walk h f n x + walk h g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [walk,toss,ih]; ring

lemma walk_const (h C : ℝ) (n : ℕ) (x : ℝ) :
    walk h (fun _ => C) n x = C := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [walk,toss,ih]; ring

lemma walk_mono {g : ℝ → ℝ} (he : ∀ x, f x ≤ g x) (h : ℝ) (n : ℕ) (x : ℝ) :
    walk h f n x ≤ walk h g n x := by
  induction n generalizing x with
  | zero => exact he _
  | succ n ih => exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

lemma walk_pos (he : ∀ x, 0 < f x) (h : ℝ) (n : ℕ) (x : ℝ) :
    0 < walk h f n x := by
  induction n generalizing x with
  | zero => exact he _
  | succ n ih => exact div_pos (add_pos (ih _) (ih _)) (by norm_num)

lemma walk_shift (h y : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walk h (fun z => f (y+z)) n x = walk h f n (y+x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [walk,toss,ih,add_assoc]


end
end OddSpin.Heat
