module

public import OddSpin.PairLoss

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-!
# The other incoming clauses

For n further clauses take the product of their up and down weights.
After the spin average the two distinguished clauses enter only through
'perturb'. Thus the four power integrals are mixed with the same
positive background measure. There is no lower bound uniform in n on
its mass, and none will be used in the Jensen defect.
-/

variable {n : ℕ} {a m : ℝ}

def up (x : Fin n → ℝ) (b : Fin n → Bool) :=
  ∏ i, (1 + sign (b i) * x i)

def down (x : Fin n → ℝ) (b : Fin n → Bool) :=
  ∏ i, (1 - sign (b i) * x i)

def partition (x : Fin n → ℝ) (b : Fin n → Bool) := (up x b + down x b)/2
def mean (x : Fin n → ℝ) (b : Fin n → Bool) := (up x b - down x b)/(up x b + down x b)

lemma append_pair {U D : ℝ} (h : 0 < U+D) (r s : ℝ) :
    (U*(1+r)*(1+s)+D*(1-r)*(1-s))/2 =
    (U+D)/2 * (1 + perturb ((U-D)/(U+D)) r s) := by
  unfold perturb
  field_simp
  ring

def lower (n : ℕ) : ℝ := (1/2:ℝ)^n
def upper (n : ℕ) : ℝ := (2:ℝ)^n
lemma lower_pos (n : ℕ) : 0 < lower n := by unfold lower; positivity
lemma lower_le (n : ℕ) : lower n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma upper_ge (n : ℕ) : 1 ≤ upper n := one_le_pow₀ (by norm_num)

lemma bounds_prod {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (1/2:ℝ) 2) :
    (∏ i, x i) ∈ Set.Icc (lower n) (upper n) := by
  constructor
  · simpa [lower] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => show (0:ℝ) ≤ 1/2 by norm_num) (fun i _ => (hx i).1)
  · simpa [upper] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (hx i).1) (fun i _ => (hx i).2)

lemma bounds_values (h : Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ a)
    (b : Fin n → Bool) :
    (partition x b)^m ∈ Set.Icc (lower n) (upper n) ∧ |mean x b| ≤ 1 := by
  have h₀ (i) : |sign (b i) * x i| ≤ a := by simpa [abs_mul] using hx i
  have hu : up x b ∈ Set.Icc (lower n) (upper n) :=
    bounds_prod (x := fun i => 1 + sign (b i)*x i) fun i => by constructor <;> linarith [(abs_le.mp (h₀ i)), h.small]
  have hd : down x b ∈ Set.Icc (lower n) (upper n) :=
    bounds_prod (x := fun i => 1 - sign (b i)*x i) fun i => by constructor <;> linarith [(abs_le.mp (h₀ i)), h.small]
  have hu' := (lower_pos n).trans_le hu.1
  have hd' := (lower_pos n).trans_le hd.1
  constructor
  · apply power_mem (lower_pos n) (lower_le n) (upper_ge n) h.interior.le h.below.le
    unfold partition
    constructor <;> linarith [hu.1,hu.2,hd.1,hd.2]
  · unfold mean
    rw [abs_div, abs_of_pos (add_pos hu' hd'),div_le_iff₀ (add_pos hu' hd'), one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- With the magnitudes and old roots fixed, average the descendant signs. -/
def bg (m : ℝ) (x q : Fin n → ℝ) (g : ℝ → ℝ) :=
  ∑ b, weight q b * (partition x b ^ m * g (mean x b))

lemma bg_bounds (h : Small a m) {x q : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ a) (hq : ∀ i, |q i| ≤ 1)
    {g : ℝ → ℝ} (hg : ∀ z, |z| ≤ 1 → g z ∈ Set.Icc (1/2:ℝ) 2) :
    bg m x q g ∈ Set.Icc (lower (n+1)) (upper (n+1)) := by
  apply convex_mem (weight_nn hq) (weight_sum q)
  intro i
  obtain ⟨hp,hb⟩ := bounds_values h hx i
  have h₀ := hg _ hb
  have hl : lower (n+1) = lower n * (1/2) := pow_succ _ _
  have hu : upper (n+1) = upper n * 2 := pow_succ _ _
  rw [hl,hu]
  exact ⟨mul_le_mul hp.1 h₀.1 (by norm_num) ((lower_pos n).le.trans hp.1),
    mul_le_mul hp.2 h₀.2 (by linarith [h₀.1]) (by linarith [upper_ge n])⟩

lemma bg_erase (m : ℝ) (x q : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ e, fair n e * bg m x (fun i => sign (e i)*q i) g = bg m x 0 g := by
  simp only [bg, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [← Finset.sum_mul,debias]
  rfl

lemma bg_avg (m : ℝ) (x q : Fin n → ℝ) (j k l r : ℝ → ℝ) :
    avg4 (bg m x q j) (bg m x q k) (bg m x q l) (bg m x q r) =
    bg m x q (fun z => avg4 (j z) (k z) (l z) (r z)) := by
  simp only [avg4,bg,← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bg_cross (m : ℝ) (x q : Fin n → ℝ) (j k l r : ℝ → ℝ) :
    cross (bg m x q j) (bg m x q k) (bg m x q l) (bg m x q r) =
    bg m x q (fun z => cross (j z) (k z) (l z) (r z)) := by
  simp only [cross,bg,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bg_cross_low (h : Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ a)
    {j k l r : ℝ → ℝ} {c : ℝ} (hh : ∀ z, |z| ≤ 1 → c ≤ cross (j z) (k z) (l z) (r z)) :
    c * bg m x 0 (fun _ => 1) ≤
    cross (bg m x 0 j) (bg m x 0 k) (bg m x 0 l) (bg m x 0 r) := by
  rw [bg_cross,bg,bg, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hp,hb⟩ := bounds_values h hx i
  have hc := mul_le_mul_of_nonneg_left (hh _ hb) ((lower_pos n).le.trans hp.1)
  have hb' := mul_le_mul_of_nonneg_left hc (weight_nn (x := 0) (by simp) i)
  linarith

lemma bg_high (h : Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ a)
    {j : ℝ → ℝ} (hh : ∀ z, |z| ≤ 1 → j z ≤ 2) :
    bg m x 0 j ≤ 2 * bg m x 0 (fun _ => 1) := by
  rw [bg,bg,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hp,hb⟩ := bounds_values h hx i
  have hc := mul_le_mul_of_nonneg_left (hh _ hb) ((lower_pos n).le.trans hp.1)
  have hb' := mul_le_mul_of_nonneg_left hc (weight_nn (x := 0) (by simp) i)
  linarith

end
end OddSpin.OneStep
