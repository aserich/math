module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory
namespace OddSpin.Replica
noncomputable section

/-!
# Conditional tree integrals on the upper plateau

With the old split t fixed, the two new splits are (s,s) along the
common stem, (t,s) and (s,t) on the two twigs, and (t,t) at the
branch point. We break the stem integral at m. The restriction
m < t is imposed in every statement evaluating this kernel.
-/

def third (m t : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ((∫ s in (0:ℝ)..m, g s s) + (∫ s in m..t, g s s) +
   (∫ s in t..1, g t s) + (∫ s in t..1, g s t) + t*g t t) / 2

lemma io_eq {a b : ℝ} (h : a ≤ b) {f g : ℝ → ℝ} (hg : ∀ t ∈ Ioc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  exact setIntegral_congr_fun measurableSet_Ioc hg

lemma io_const {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ} {c : ℝ}
    (hg : ∀ t ∈ Ioc a b, f t = c) : (∫ t in a..b, f t) = (b-a)*c := by
  rw [io_eq h (g := fun _ => c) hg, intervalIntegral.integral_const, smul_eq_mul]

variable {m t : ℝ} {v : ℝ → ℝ}

lemma affine_integral (v : ℝ → ℝ) {a b : ℝ} (hv : IntervalIntegrable v volume a b)
    (c d : ℝ) :
    (∫ s in a..b, c + d*v s) = (b-a)*c + d*(∫ s in a..b, v s) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (hv.const_mul d),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]

/-- On the upper branches the two new splits enter affinely. The
contribution on the lower part of the common stem may be different. -/
theorem third_action (hm : 0 ≤ m) (ht : t ∈ Ioc m 1)
    (hv : IntervalIntegrable v volume m 1)
    (g : ℝ → ℝ → ℝ) (lo c d e : ℝ)
    (hlo : ∀ s ∈ Ioc 0 m, g s s = lo)
    (hhi : ∀ s ∈ Ioc m 1, ∀ z ∈ Ioc m 1, g s z = c + d * v s + e * v z) :
    third m t g =
    (m*lo + (2-m)*c + (d+e)*(v t + ∫ s in m..1, v s)) / 2 := by
  have h₁ : Ioc m t ⊆ Ioc m 1 := Ioc_subset_Ioc le_rfl ht.2
  have h₂ : Ioc t 1 ⊆ Ioc m 1 := Ioc_subset_Ioc ht.1.le le_rfl
  have va : IntervalIntegrable v volume m t :=
    hv.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.le.trans ht.2)]
                    exact Icc_subset_Icc le_rfl ht.2)
  have vb : IntervalIntegrable v volume t 1 :=
    hv.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le (ht.1.le.trans ht.2)]
                    exact Icc_subset_Icc ht.1.le le_rfl)
  have e₁ : ∀ s ∈ Ioc m t, g s s = c+(d+e)*v s := by
    intro s hs
    rw [hhi s (h₁ hs) s (h₁ hs)]
    ring
  have e₂ : ∀ s ∈ Ioc t 1, g t s = (c+d*v t)+e*v s := fun s hs => hhi t ht s (h₂ hs)
  have e₃ : ∀ s ∈ Ioc t 1, g s t = (c+e*v t)+d*v s := by
    intro s hs
    rw [hhi s (h₂ hs) t ht]
    ring
  unfold third
  rw [io_const hm hlo,io_eq ht.1.le (g := fun s => c+(d+e)*v s) e₁,
    io_eq ht.2 (f := fun s => g t s) (g := fun s => (c+d*v t)+e*v s) e₂,
    io_eq ht.2 (f := fun s => g s t) (g := fun s => (c+e*v t)+d*v s) e₃,
    affine_integral v va,affine_integral v vb,affine_integral v vb,
    hhi t ht t ht,← intervalIntegral.integral_add_adjacent_intervals va vb]
  ring

def triple (m t Q : ℝ) (v : ℝ → ℝ) : ℝ :=
  third m t fun s z => if m < s then Q*v z else 0

lemma triple_eq (hm : 0 ≤ m) (ht : t ∈ Ioc m 1)
    (hv : IntervalIntegrable v volume m 1) (Q : ℝ) :
    triple m t Q v = Q/2*(v t + ∫ s in m..1, v s) := by
  unfold triple
  rw [third_action hm ht hv _ 0 0 0 Q]
  · ring
  · exact fun s hs => ite_eq_right (not_lt.mpr hs.2)
  · intro s hs z _
    simp [hs.1]

/-- Conditional law of t₃₄ after the other three paths are exposed.
The length on the third path contributes Lebesgue measure. Summing
the lengths and branch masses off that path gives the two atoms. -/
def fourth (s z : ℝ) (f : ℝ → ℝ) :=
  ((∫ r in (0:ℝ)..1, f r) + f s + f z) / 3

/-- t₁₂ > m is already fixed. A third path attaching below the
cut gives the two-block moment Q². Otherwise all four are in one
block and give the fourth moment T. A singleton gives zero. -/
def quad (m t Q T : ℝ) (v : ℝ → ℝ) :=
  third m t fun s z => fourth s z fun r =>
    if m < r then (if m < s then T else Q^2)*v r else 0

lemma weighted_tail (hm : 0 ≤ m) (hm' : m ≤ 1) (c : ℝ) (v : ℝ → ℝ) :
    (∫ r in (0:ℝ)..1, if m < r then c*v r else 0) =
      c * ∫ r in m..1, v r := by
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hm']
  have ee : (fun r => if m < r then c*v r else (0:ℝ)) =
      (Ioi m).indicator (fun r => c*v r) := by ext r; simp [indicator]
  rw [ee,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi m ∩ Ioc 0 1 = Ioc m 1 := by
    ext r
    simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,hm.trans_lt h.1,h.2⟩
  rw [he,integral_const_mul]

lemma quad_eq (hm : 0 ≤ m) (ht : t ∈ Ioc m 1)
    (hv : IntervalIntegrable v volume m 1) (Q T : ℝ) :
    quad m t Q T v = T/3*v t + ((m*Q^2+(4-m)*T)/6)*(∫ s in m..1, v s) := by
  let I := ∫ s in m..1, v s
  unfold quad
  rw [third_action hm ht hv _ (Q^2*I/3) (T*I/3) (T/3) (T/3)]
  · unfold I; ring
  · intro s hs
    rw [fourth,weighted_tail hm (ht.1.le.trans ht.2)]
    simp [not_lt.mpr hs.2, I]
  · intro s hs z hz
    rw [fourth,weighted_tail hm (ht.1.le.trans ht.2)]
    simp only [hs.1,hz.1,ite_true]
    unfold I
    ring

def action (m Q T t : ℝ) (v : ℝ → ℝ) :=
  v t - 4 * triple m t Q v + 3 * quad m t Q T v

/-- Lemma 12.2. Supports are implemented by restricting this integral
to the upper plateau. There is no mean-zero assumption on v. -/
theorem mean_zero (hm : 0 ≤ m) (hm' : m ≤ 1)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u volume m 1)
    (hv : IntervalIntegrable v volume m 1)
    (huv : IntervalIntegrable (fun s => u s * v s) volume m 1)
    (hzero : ∫ s in m..1, u s = 0) (Q T : ℝ) :
    (∫ t in m..1, u t * action m Q T t v) = (1-2*Q+T)*(∫ t in m..1, u t * v t) := by
  let C := (-2*Q+(m*Q^2+(4-m)*T)/2)*(∫ s in m..1, v s)
  have hf (t) (ht : t ∈ Ioc m 1) :
      u t * action m Q T t v = (1-2*Q+T)*(u t * v t) + C*u t := by
    rw [action,triple_eq hm ht hv, quad_eq hm ht hv]
    unfold C
    ring
  rw [io_eq hm' (g := fun t => (1-2*Q+T)*(u t*v t)+C*u t) hf,
    intervalIntegral.integral_add (huv.const_mul _) (hu.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hzero]
  ring

end
end OddSpin.Replica
