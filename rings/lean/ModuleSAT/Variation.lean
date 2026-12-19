module
public import ModuleSAT.TestBound

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

/-- The full l¹ distance, twice total variation. -/
def variation (p q : Dist X) := ∑ x, |p x - q x|

theorem variation_nn (p q : Dist X) : 0 ≤ variation p q := sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem variation_zero (p : Dist X) : variation p p = 0 := by simp [variation]

theorem variation_symm (p q : Dist X) : variation p q = variation q p := by
  simp only [variation,abs_sub_comm (p _) (q _)]

theorem variation_triangle (p q r : Dist X) :
    variation p r ≤ variation p q + variation q r := by
  unfold variation
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem variation_diff {p' q' : Dist X} :
    |variation p q - variation p' q'| ≤ variation p p' + variation q q' := by
  rw [abs_le]
  constructor
  · have hh := variation_triangle p' p q'
    rw [variation_symm p' p] at hh
    linarith [variation_triangle p q q']
  have hh := variation_triangle p' q' q
  rw [variation_symm q' q] at hh
  linarith [variation_triangle p p' q]

theorem variation_near (p q : Dist X) : Near p q (variation p q) := by
  refine ⟨variation_nn _ _,?_⟩
  intro b _ f hf
  unfold variation Dist.E
  rw [← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,mul_comm,abs_mul]
  exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)

theorem Near.variation_le (h : Near p q s) : variation p q ≤ s := by
  let f (i) : ℝ := if p i < q i then -1 else 1
  have hh (i : X) : |f i| ≤ 1 := by unfold f;split <;> norm_num
  have he : variation p q = p.E f - q.E f := by
    unfold Dist.E variation
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sub_mul]
    by_cases h : p i < q i
    · simp [f,h,abs_of_neg (sub_neg.mpr h)]
    simp [f,h,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
  rw [he]
  exact (le_abs_self _).trans ((h.bound zero_le_one hh).trans_eq (one_mul _))

theorem Near.range (h : Near p q s) {f : X → ℝ} (hf : ∀ i, a ≤ f i) (hg : ∀ i, f i ≤ b)
    (hab : a ≤ b) : p.E f - q.E f ≤ (b-a)*s/2 := by
  have hh (i) : |f i - (a+b)/2| ≤ (b-a)/2 := by
    rw [abs_le]
    constructor <;> linarith [hf i,hg i]
  have he := h.bound (show 0 ≤ (b-a)/2 by linarith) hh
  rw [Dist.sub,Dist.const,Dist.sub,Dist.const] at he
  linarith [(abs_le.mp he).2]

end
end ModuleSAT

