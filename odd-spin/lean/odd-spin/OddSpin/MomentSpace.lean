module

public import OddSpin.Replicon
public import OddSpin.Remainder

@[expose] public section
open MeasureTheory Filter
namespace OddSpin.Moment
noncomputable section

/-!
# Weighted moment coordinates

The pairs are indexed by i=0. Slot i contains the split tree of 2i+2
paths. All representatives are measurable and bounded everywhere.
Identities in the resulting space only hold up to a null set in each
slot. The weights are positive even for very high orders.
-/

structure Slot where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]

attribute [instance] Slot.meas Slot.prob

abbrev Space := ℕ → Slot

def axis (H : Space) : ℕ → Slot
  | 0 => ⟨ℝ,Replica.unit⟩
  | i+1 => H i

abbrev Box (H : Space) := (i : ℕ) → (axis H i).Ω → ℝ

variable {H : Space} {x y v : Box H} {a b r s : ℝ}

def pair (x : Box H) : ℝ → ℝ := x 0

def Same (x y : Box H) := ∀ i, x i =ᵐ[(axis H i).law] y i

structure Bdd (x : Box H) (r : ℝ) : Prop where
  meas : ∀ i, Measurable (x i)
  bd : ∀ i t, |x i t| ≤ r

abbrev Cube (x : Box H) := Bdd x 1

lemma Bdd.pair_meas (h : Bdd x r) : Measurable (pair x) := h.meas 0

lemma Bdd.pair_bd (h : Bdd x r) (t : ℝ) : |pair x t| ≤ r := h.bd 0 t

lemma Bdd.sub (hx : Bdd x r) (hy : Bdd y s) : Bdd (x-y) (r+s) where
  meas i := (hx.meas i).sub (hy.meas i)
  bd i t := (abs_sub _ _).trans (add_le_add (hx.bd i t) (hy.bd i t))

lemma Bdd.prod (hx : Bdd x r) (hy : Bdd y s) : Bdd (x*y) (r*s) where
  meas i := (hx.meas i).mul (hy.meas i)
  bd i t := by
    simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hx.bd i t) (hy.bd i t) (abs_nonneg _) ((abs_nonneg _).trans (hx.bd i t))

lemma Cube.pow (hx : Cube x) (p : ℕ) : Cube (x^p) where
  meas i := (hx.meas i).pow_const p
  bd i t := Replica.abs_pow_le (hx.bd i t) p

lemma Bdd.int (hx : Bdd x r) (i : ℕ) : Integrable (x i) (axis H i).law :=
  Replica.bounded (hx.meas i) (hx.bd i)

def weight (a : ℝ) (i : ℕ) := (a^2)^i/(i+1:ℝ)

theorem weight_pos (ha : 0 < a) (i : ℕ) : 0 < weight a i := by unfold weight; positivity

lemma weight_nonneg (a : ℝ) (i : ℕ) : 0 ≤ weight a i := by unfold weight; positivity

@[simp] lemma weight_zero (a : ℝ) : weight a 0 = 1 := by simp [weight]

theorem summable_weight (ha : a ∈ Set.Ioo (0:ℝ) 1) : Summable (weight a) :=
  Summable.of_nonneg_of_le (weight_nonneg a) (fun i =>
    div_le_self (by positivity : 0 ≤ (a^2)^i) (by simp : 1 ≤ (i+1:ℝ)))
    (summable_geometric_of_lt_one (sq_nonneg a) (pow_lt_one₀ ha.1.le ha.2 (by decide)))

def slotProd (x y : Box H) (i : ℕ) := ∫ t, x i t * y i t ∂(axis H i).law
def slotSq (x : Box H) (i : ℕ) := ∫ t, x i t ^ 2 ∂(axis H i).law
def dot (a : ℝ) (x y : Box H) := ∑' i, weight a i * slotProd x y i
def sq (a : ℝ) (x : Box H) := dot a x x
def size (a : ℝ) (x : Box H) := Real.sqrt (sq a x)

lemma dot_sum (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : Bdd x r) (hy : Bdd y s) :
    Summable fun i => weight a i * slotProd x y i := by
  apply Summable.of_norm_bounded ((summable_weight ha).mul_right (r*s))
  intro i
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg a i)]
  exact mul_le_mul_of_nonneg_left
    (Replica.avg_bdd (ν := (axis H i).law) ((hx.prod hy).bd i)) (weight_nonneg a i)

lemma sq_eq (a : ℝ) (x : Box H) :
    sq a x = ∑' i, weight a i * slotSq x i := by
  simp only [sq,dot,slotProd,slotSq,pow_two]

lemma sq_sum (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : Bdd x r) :
    Summable fun i => weight a i * slotSq x i := by
  simpa only [slotProd,slotSq,pow_two] using dot_sum ha hx hx

lemma slot_nonneg (x : Box H) (i : ℕ) : 0 ≤ slotSq x i :=
  integral_nonneg fun _ => sq_nonneg _

lemma sq_nonneg' (a : ℝ) (x : Box H) : 0 ≤ sq a x := by
  rw [sq_eq]
  exact tsum_nonneg fun i => mul_nonneg (weight_nonneg _ _) (slot_nonneg _ _)

lemma size_sq (a : ℝ) (x : Box H) : size a x ^ 2 = sq a x :=
  Real.sq_sqrt (sq_nonneg' _ _)

lemma slot_le (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : Bdd x r) (i : ℕ) :
    weight a i * slotSq x i ≤ sq a x := by
  rw [sq_eq]
  exact (sq_sum ha hx).le_tsum i fun j _ => mul_nonneg (weight_nonneg _ _) (slot_nonneg _ _)

lemma pair_le (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : Bdd x r) :
    Replica.sq (pair x) ≤ sq a x := by
  have hl := slot_le ha hx 0
  rw [weight_zero,one_mul] at hl
  exact hl

theorem ae_eq_of_zero (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hx : Cube x) (hy : Cube y) (h : sq a (x-y) = 0) : Same x y := by
  have hv := hx.sub hy
  intro i
  have h₁ := slot_le ha hv i
  rw [h] at h₁
  have h₂ := le_antisymm (nonpos_of_mul_nonpos_right h₁ (weight_pos ha.1 _))
    (slot_nonneg _ _)
  have hi : Integrable (fun t => (x-y) i t ^ 2) (axis H i).law := by
    simp_rw [pow_two]
    exact (hv.prod hv).int i
  have h₃ := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hi).mp h₂
  filter_upwards [h₃] with w hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

def orthogonal (x y : Box H) (i : ℕ) : Prop := slotProd x y i = 0

end
end OddSpin.Moment
