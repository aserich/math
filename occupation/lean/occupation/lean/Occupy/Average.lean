module
public import Occupy.Batch

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

variable {I J : Type} {S : Finset I} {f g : I → ℝ} {a b : ℝ}

/-- Uniform average, with the harmless convention of zero on the empty set. -/
def av (S : Finset I) (f : I → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

theorem av_congr (h : ∀ i ∈ S, f i = g i) : av S f = av S g := by
  rw [av,av,sum_congr rfl h]

theorem av_mono (h : ∀ i ∈ S, f i ≤ g i) : av S f ≤ av S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem av_nonneg (h : ∀ i ∈ S, 0 ≤ f i) : 0 ≤ av S f :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem av_const (h : S.Nonempty) (a : ℝ) : av S (fun _ => a) = a := by
  have := card_pos.mpr h
  rw [av,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem av_le (hS : S.Nonempty) (h : ∀ i ∈ S, f i ≤ a) : av S f ≤ a :=
  (av_mono (g:=fun _ => a) h).trans_eq (av_const hS a)

theorem le_av (hS : S.Nonempty) (h : ∀ i ∈ S, a ≤ f i) : a ≤ av S f :=
  (av_const hS a).symm.trans_le (av_mono h)

theorem av_add (S : Finset I) (f g : I → ℝ) :
    av S (fun x => f x + g x) = av S f + av S g := by
  rw [av,av,av,sum_add_distrib,add_div]

theorem av_sub (S : Finset I) (f g : I → ℝ) :
    av S (fun x => f x - g x) = av S f - av S g := by
  rw [av,av,av,sum_sub_distrib,sub_div]

theorem av_mul (S : Finset I) (f : I → ℝ) (a : ℝ) :
    av S (fun x => f x * a) = av S f * a := by rw [av,av,← sum_mul]; ring

theorem mul_av (S : Finset I) (a : ℝ) (f : I → ℝ) :
    av S (fun x => a * f x) = a * av S f := by rw [av,av,← mul_sum,mul_div_assoc]

theorem av_div (S : Finset I) (f : I → ℝ) (a : ℝ) :
    av S (fun x => f x / a) = av S f / a := by simp only [div_eq_mul_inv,av_mul]

theorem av_sum (S : Finset I) (T : Finset J) (f : I → J → ℝ) :
    av S (fun x => ∑ y ∈ T, f x y) = ∑ y ∈ T, av S (fun x => f x y) := by
  unfold av
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem av_comm (S : Finset I) (T : Finset J) (f : I → J → ℝ) :
    av S (fun x => av T (f x)) = av T (fun y => av S (fun x => f x y)) := by
  unfold av
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

theorem av_times (hS : S.Nonempty) (f : I → ℝ) :
    av S f * S.card = ∑ i ∈ S, f i := by
  have := card_pos.mpr hS
  rw [av,div_mul_cancel₀ _ (by positivity)]

theorem av_control (hS : S.Nonempty) (h : ∀ i ∈ S, |f i - a| ≤ b) :
    |av S f - a| ≤ b := by
  rw [abs_le]
  constructor
  · have := le_av (a:=a-b) hS (f:=f) fun i hi => by linarith [(abs_le.mp (h i hi)).1]
    linarith
  · have := av_le (a:=a+b) hS (f:=f) fun i hi => by linarith [(abs_le.mp (h i hi)).2]
    linarith

open scoped Classical in
def prob (S : Finset I) (p : I → Prop) : ℝ := av S (fun i => if p i then 1 else 0)

theorem prob_card (S : Finset I) (p : I → Prop) [DecidablePred p] :
    prob S p = ((S.filter p).card:ℝ) / S.card := by
  unfold prob av
  refine congrArg (fun z : ℝ => z / S.card) (Eq.trans ?_ (sum_boole p S))
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

theorem prob_mono {p q : I → Prop} (h : ∀ i ∈ S, p i → q i) : prob S p ≤ prob S q := by
  apply av_mono
  intro i hi
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h i hi h1) h2
  · exact zero_le_one
  · exact le_rfl

theorem prob_nn (S : Finset I) (p : I → Prop) : 0 ≤ prob S p :=
  av_nonneg fun _ _ => by split <;> norm_num
end
end Occupy
