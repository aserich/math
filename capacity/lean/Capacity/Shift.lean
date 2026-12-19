module

public import Capacity.Local

/-!
The half-line shift, with truncation at both ends fully accounted for.
We require only the two local information comparisons, ordered data,
and affine mixing of the incidence cost through the window. An element
of E is a vector of experiments. More informative means greater.
-/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

/-- Adding a delay to nonnegative terms can only reduce a prefix sum. -/
theorem delay_prefix (f g : ℕ → ℝ) (j n : ℕ) (hf : ∀ i, 0 ≤ f i)
    (early : ∀ i < j, g i = 0) (late : ∀ i, g (j+i) = f i) :
    ∑ i ∈ range n, g i ≤ ∑ i ∈ range n, f i := by
  by_cases hn : n ≤ j
  · rw [sum_eq_zero (s:=range n) (f:=g)
          (fun i hi ↦ early i ((mem_range.mp hi).trans_le hn))]
    exact sum_nonneg (fun i _ ↦ hf i)
  have hj : j ≤ n := by omega
  rw [← sum_range_add_sum_Ico g hj, sum_eq_zero (s:=range j)
    (fun i hi ↦ early i (mem_range.mp hi)), zero_add, sum_Ico_eq_sum_range]
  simp only [late]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n j)) (fun i _ _ ↦ hf i)

theorem window_diff (f : ℕ → ℝ) (i w : ℕ) :
    ∑ j ∈ range w, (f (i-j)-f (i+1-j)) = f (i+1-w)-f (i+1) := by
  have h := sum_range_sub (fun j ↦ f (i+1-j)) w
  simpa only [Nat.add_sub_add_right, Nat.sub_zero] using h

structure Comparison (E : Type*) [Preorder E] where
  R : E → ℝ
  V : E → ℝ
  U : E → E → ℝ
  J : E → ℝ
  entropy : E → ℝ
  B : E → E
  D : E → E
  ordered : Monotone D
  prior : ∀ y x x', x ≤ x' → U y x' ≤ U y x
  prior_hi : ∀ y x x', x ≤ x' → U y x - U y x' ≤ entropy x - entropy x'
  gain_lo : ∀ y y' x, y ≤ y' → 0 ≤ U y' x - U y x
  gain_hi : ∀ y y' x, y ≤ y' → U y' x - U y x ≤ J y' - J y
  diminishing : ∀ y y' x x', y ≤ y' → x ≤ x' →
    U y' x' - U y x' ≤ U y' x - U y x
  site : ∀ y y', y ≤ y' → U y' (B y') - U y (B y') ≤ R y' - R y
  check : ∀ x x', x ≤ x' → U (D x') x' - U (D x') x ≤ V x' - V x

variable {E : Type*} [Preorder E] (c : Comparison E)

/-- Index 0 is the public half-line, so natural subtraction implements the clamp. -/
structure Profile (w : ℕ) where
  μ : ℕ → E
  x : ℕ → E
  y : ℕ → E
  decμ : Antitone μ
  decx : Antitone x
  decy : Antitone y
  τ : ℕ → ℝ
  advance : ∀ i, (c.B (y i) ≤ μ i ∧ 0 ≤ τ i) ∨
    (μ i ≤ c.B (y i) ∧ c.entropy (μ i) - c.entropy (c.B (y i)) ≤ τ i)
  avgx : ∀ e i, (w:ℝ) * c.U e (x i) = ∑ j ∈ range w, c.U e (μ (i-j))
  avgy : ∀ e i, (w:ℝ) * c.U (y i) e = ∑ j ∈ range w, c.U (c.D (x (i+j))) e

namespace Profile
variable {c} {w : ℕ} (p : Profile c w)

def cost (i : ℕ) : ℝ := c.R (p.y i) + c.V (p.x i) - c.U (p.y i) (p.μ i)
def value (i : ℕ) : ℝ := c.J (c.D (p.x i))
def forward (i j : ℕ) : ℝ :=
  c.U (c.D (p.x (i+1+j))) (p.μ (i+1)) - c.U (c.D (p.x (i+1+j))) (p.μ i)
def backward (i j : ℕ) : ℝ :=
  c.U (c.D (p.x (i+1))) (p.μ (i+1-j)) - c.U (c.D (p.x (i+1))) (p.μ (i-j))

theorem transposition (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range w, p.backward i j) ≤
    (∑ i ∈ range n, ∑ j ∈ range w, p.forward i j) := by
  rw [sum_comm, sum_comm (s:=range n)]
  refine sum_le_sum ?_
  intro j _
  apply delay_prefix _ _ j n
  · intro i
    exact sub_nonneg.mpr (c.prior _ _ _ (p.decμ (Nat.le_succ i)))
  · intro i hij
    unfold backward
    rw [Nat.sub_eq_zero_of_le (show i+1 ≤ j by omega),
        Nat.sub_eq_zero_of_le hij.le, sub_self]
  · intro i
    unfold backward forward
    rw [show j+i+1-j = i+1 by omega, show j+i-j = i by omega,
        show j+i+1 = i+1+j by omega]

/-- The two adjacent forward windows differ only in their first and last terms. -/
theorem site_gain (i : ℕ) (e : E) :
    (w:ℝ) * (c.U (p.y i) e-c.U (p.y (i+1)) e) =
      c.U (c.D (p.x i)) e - c.U (c.D (p.x (i+w))) e := by
  rw [mul_sub, p.avgy, p.avgy, ← sum_sub_distrib]
  have h := sum_range_sub' (fun j ↦ c.U (c.D (p.x (i+j))) e) w
  simpa only [Nat.add_zero, show ∀ j, i+1+j = i+(j+1) from fun j ↦ by omega] using h

/-- Charging the time increment after, rather than before, the forward-window
cancellation pays τ only once in the width-scaled inequality. -/
theorem one_site (i : ℕ) :
    ∑ j ∈ range w, p.forward i j ≤
      (w:ℝ) * ((c.R (p.y i)-c.R (p.y (i+1))) -
        (c.U (p.y i) (p.μ i) - c.U (p.y (i+1)) (p.μ (i+1)))) + p.τ i := by
  have hy := p.decy (Nat.le_succ i)
  have hw : 0 ≤ (w:ℝ) := Nat.cast_nonneg w
  have hsite := mul_le_mul_of_nonneg_left (c.site _ _ hy) hw
  unfold forward
  rw [sum_sub_distrib, ← p.avgy, ← p.avgy]
  rcases p.advance i with ⟨hb,ht⟩|⟨hb,ht⟩
  · linarith only [hsite, mul_le_mul_of_nonneg_left (c.diminishing _ _ _ _ hy hb) hw, ht]
  · linarith only [hsite,p.site_gain i (p.μ i),p.site_gain i (c.B (p.y i)),
      c.prior_hi (c.D (p.x i)) _ _ hb, c.prior (c.D (p.x (i+w))) _ _ hb, ht]

theorem check_gain (i : ℕ) (e : E) :
    (w:ℝ) * (c.U e (p.x i)-c.U e (p.x (i+1))) =
      c.U e (p.μ (i+1-w)) - c.U e (p.μ (i+1)) := by
  rw [mul_sub, p.avgx, p.avgx, ← sum_sub_distrib]
  exact window_diff (fun j ↦ c.U e (p.μ j)) i w

theorem one_check (i : ℕ) :
    -(∑ j ∈ range w, p.backward i j) - (p.value i-p.value (i+1)) ≤
      (w:ℝ) * (c.V (p.x i)-c.V (p.x (i+1))) := by
  have hx := p.decx (Nat.le_succ i)
  have hd := c.ordered hx
  have h := mul_le_mul_of_nonneg_left (c.check _ _ hx) (Nat.cast_nonneg (α:=ℝ) w)
  rw [p.check_gain] at h
  unfold backward value
  rw [sum_sub_distrib, ← p.avgx, ← p.avgx, neg_sub, ← mul_sub, p.check_gain]
  linarith only [h, c.gain_lo _ _ (p.μ (i+1-w)) hd, c.gain_hi _ _ (p.μ (i+1)) hd]

theorem one_step (i : ℕ) :
    (∑ j ∈ range w, p.forward i j) - (∑ j ∈ range w, p.backward i j) -
       (p.value i - p.value (i+1)) ≤ w * (p.cost i-p.cost (i+1)) + p.τ i := by
  unfold cost
  linarith only [p.one_site i, p.one_check i]

/-- Every finite prefix enjoys a one-window loss, including the right boundary. -/
theorem shift (n : ℕ) :
    (w:ℝ) * (p.cost n-p.cost 0) ≤ p.value 0-p.value n + ∑ i ∈ range n, p.τ i := by
  have h := sum_le_sum (s:=range n) (fun i _ ↦ p.one_step i)
  rw [sum_sub_distrib, sum_sub_distrib, sum_range_sub', sum_add_distrib,
      ← Finset.mul_sum, sum_range_sub'] at h
  linarith only [h,p.transposition n]

/-- Upper bound on every finite section at the given round. -/
theorem prefix_bound (hw : 0 < w) {H₀ C : ℝ} (n : ℕ)
    (left : p.cost 0 ≤ H₀) (bound : p.value 0-p.value n ≤ C) :
    p.cost n - H₀ ≤ C/w + (∑ i ∈ range n, p.τ i)/w := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have h : p.cost n - p.cost 0 ≤ (C + ∑ i ∈ range n, p.τ i)/w := by
    apply (le_div_iff₀ hw').mpr
    linarith only [p.shift n, bound]
  rw [add_div] at h
  linarith

end Profile
end
end Capacity

