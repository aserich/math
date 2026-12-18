module
public import Cycles.Sandwich
public import Cycles.Spins

@[expose] public section
namespace Cycles.Marginal
noncomputable section
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

def score (x : Spin b) : ℝ := x.val
def value (i : I) (x : I → Spin b) := score (x i)

theorem score_mono : Monotone (score (b := b)) :=
  fun _ _ h => Nat.cast_le.mpr h

theorem score_bot : score (⊥ : Spin b) = 0 := Nat.cast_zero
theorem score_top : score (⊤ : Spin b) = b := rfl

variable (p : Dist (I → Spin b)) (i j : I)
def law := p.image (fun x => x j)
def mean (a : Spin b) := (p.given (pin j a)).E (value i)
def covariance := p.E (fun x => value i x * value j x) - p.E (value i) * p.E (value j)

variable {p}
theorem ordered_mean (hp : ∀ x, 0 < p x) (hl : p.LSM) : Monotone (mean p i j) := by
  have h (a : Spin b) : 0 < p.event (pin j a) := p.event_pos hp ⟨fun _ => a,rfl⟩
  intro a c he
  refine p.ordered hl (h _) (h _) ?_ _ (fun _ => Nat.cast_nonneg _) (fun _ _ e => score_mono (e i))
  intro x y hx hy
  change x j = a at hx
  change y j = c at hy
  change x j ⊓ y j = a ∧ x j ⊔ y j = c
  rw [hx,hy]
  exact ⟨inf_eq_left.mpr he,sup_eq_right.mpr he⟩

theorem total_mean (hp : ∀ x, 0 < p x) (f : (I → Spin b) → ℝ) :
    p.E (fun x => (p.given (pin j (x j))).E f) = p.E f := by
  have h := tower p hp (full (S := {j})) f
  rw [p.given_true] at h
  have e (x : I → Spin b) : slice (fun _ => True) {j} x = pin j (x j) := by
    funext y; simp [slice,Same,pin]
  simp_rw [e] at h
  exact h

theorem cov_eq (hp : ∀ x, 0 < p x) :
    covariance p i j =
    (law p j).E (fun a => mean p i j a * score a) -
    (law p j).E (mean p i j) * (law p j).E score := by
  unfold covariance law
  rw [Dist.image_E,Dist.image_E,Dist.image_E]
  have hm : p.E (fun x => mean p i j (x j)) = p.E (value i) := total_mean j hp _
  rw [hm]
  congr 1
  refine (total_mean j hp _).symm.trans (Dist.eq _ ?_)
  intro x
  unfold mean
  rw [← Dist.right]
  apply sum_congr rfl
  intro y _
  have he : 0 < p.event (pin j (x j)) := p.event_pos hp ⟨x,rfl⟩
  by_cases hy : pin j (x j) y
  · change y j = x j at hy
    simp only [value,hy]
  rw [p.given_out he hy,zero_mul,zero_mul]

theorem double (d : Dist (Spin b)) (f : Spin b → ℝ) :
    d.E (fun a => d.E (fun c => (f a - f c) * (score a - score c))) =
      2 * (d.E (fun a => f a * score a) - d.E f * d.E score) := by
  have h (a : Spin b) : d.E (fun c => (f a - f c) * (score a - score c)) =
      f a * score a - f a * d.E score - d.E f * score a + d.E (fun c => f c * score c) := by
    simp_rw [show ∀ c, (f a - f c) * (score a - score c) =
      f a * score a - f a * score c - f c * score a + f c * score c from fun _ => by ring]
    rw [Dist.add,Dist.sub,Dist.sub,Dist.const,Dist.left,Dist.right]
  simp_rw [h]
  rw [Dist.add,Dist.sub,Dist.sub,Dist.const,Dist.right,Dist.left]
  ring

def Extremes (p : Dist (I → Spin b)) (α : ℝ) :=
  ∀ i, α ≤ law p i ⊥ ∧ α ≤ law p i ⊤

theorem two_terms (d : Dist (Spin b)) (f : Spin b → ℝ) (hm : Monotone f)
    (hb : 1 ≤ b) {α : ℝ} (ha : 0 < α) (hl : α ≤ d ⊥) (hu : α ≤ d ⊤) :
    (b:ℝ)*α^2*(f ⊤ - f ⊥) ≤ d.E (fun a => f a * score a) - d.E f * d.E score := by
  let F (a c : Spin b) := (f a - f c)*(score a-score c)
  have hn (a c : Spin b) : 0 ≤ F a c := by
    rcases le_total a c with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr (score_mono h))
    exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr (score_mono h))
  have hne : (⊥ : Spin b) ≠ ⊤ := fun h => by
    have he := congrArg Fin.val h
    change 0 = b at he; omega
  have h1 : d ⊥ * (d ⊤ * F ⊥ ⊤) + d ⊤ * (d ⊥ * F ⊤ ⊥) ≤ d.E (fun a => d.E (F a)) := by
    have he (a c : Spin b) : d c * F a c ≤ d.E (F a) :=
      single_le_sum (f := fun i => d i * F a i) (fun i _ => mul_nonneg (d.nn i) (hn a i)) (mem_univ _)
    refine (add_le_add (mul_le_mul_of_nonneg_left (he ⊥ ⊤) (d.nn _))
      (mul_le_mul_of_nonneg_left (he ⊤ ⊥) (d.nn _))).trans ?_
    rw [← sum_pair (f := fun a => d a * d.E (F a)) hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => mul_nonneg (d.nn _) (d.nonneg (hn a)))
  unfold F at h1
  rw [double,score_top,score_bot] at h1
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hu ha.le (d.nn _)) (sub_nonneg.mpr (hm (bot_le : (⊥ : Spin b) ≤ ⊤)))) (Nat.cast_nonneg (α := ℝ) b)
  linarith only [h1,h2]

theorem cov_bound (hp : ∀ x, 0 < p x) (hl : p.LSM)
    (hb : 1 ≤ b) {α : ℝ} (ha : 0 < α) (he : Extremes p α) :
    (b:ℝ)*α^2*(mean p i j ⊤ - mean p i j ⊥) ≤ covariance p i j := by
  rw [cov_eq i j hp]
  exact two_terms _ _ (ordered_mean i j hp hl) hb ha (he j).1 (he j).2

end
end Cycles.Marginal
