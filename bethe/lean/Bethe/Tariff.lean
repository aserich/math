module
public import Bethe.GWThreshold

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {d r : ℕ} {W δ c : ℝ} {Q : Palette} {U : ℕ → Tree} {f : ℝ → ℝ}

/-- A nonnegative bounded function of a single edge mark. -/
structure Tariff (W : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  band : ∀ x ∈ Set.Icc (0:ℝ) W, f x ∈ Set.Icc (0:ℝ) W
  lip : ∀ x ∈ Set.Icc (0:ℝ) W, ∀ y ∈ Set.Icc (0:ℝ) W, |f x-f y| ≤ |x-y|

variable (T f)
def bill (v : T.V) := T.star (fun v i => f (T.w v i)) v
def billCap (d : ℕ) (v : T.V) := if T.degree v ≤ d then T.bill f v else 0
def degreeMean := ∫ v, (T.degree v : ℝ) ∂T.μ

variable {T f}

theorem bill_int (hf : Tariff W f) (ht : T.Bounded W) (h : T.FiniteMean) :
    Integrable (T.bill f) T.μ :=
  T.star_int h (fun i => hf.meas.comp (T.mw i)) fun v i _ =>
    let he := hf.band _ ⟨T.hw v i,ht.2.2 v i⟩
    (abs_of_nonneg he.1).trans_le he.2

theorem billCap_norm (hf : Tariff W f) (ht : T.Bounded W) (d : ℕ) (v : T.V) :
    |T.billCap f d v| ≤ T.degree v * W := by
  rw [billCap];split
  · exact T.star_bound fun i _ =>
      let he := hf.band _ ⟨T.hw v i,ht.2.2 v i⟩
      (abs_of_nonneg he.1).trans_le he.2
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) ht.1

theorem billCap_meas {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) (T : Tree) :
    Measurable (T.billCap g d) :=
  Measurable.ite (measurableSet_le T.mdegree measurable_const)
    (T.mstar (fun i => hg.comp (T.mw i))) measurable_const

def more (f : ℝ → ℝ) (Q : Palette) (δ : ℝ) (x : ℝ) := max 0 (f (Q.eval x)-δ)

theorem more_m (hf : Tariff W f) (Q : Palette) (δ : ℝ) :
    Measurable (more f Q δ) :=
  measurable_const.max ((hf.meas.comp Q.meas_eval).sub measurable_const)

theorem approximation (hf : Tariff W f) (hq : Q.Mesh W δ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) W) :
    more f Q δ x ∈ Set.Icc (f x - 2*δ) (f x) := by
  have he := (hf.lip _ hx _ (hq.bounds (Q.mark x))).trans_lt (hq.near _ hx)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  unfold more Palette.eval
  exact ⟨(by linarith only [h₂] : _ ≤ f (Q.read (Q.mark x))-δ).trans (le_max_right ..),
    max_le (hf.band _ hx).1 (by linarith only [h₁])⟩

theorem more_norm (hf : Tariff W f) (ht : T.Bounded W) (hq : Q.Mesh W δ) (d : ℕ) (v : T.V) :
    |T.billCap (more f Q δ) d v| ≤ T.degree v * W := by
  unfold billCap;split
  · refine T.star_bound fun i _ => ?_
    have he : T.w v i ∈ Set.Icc (0:ℝ) W := ⟨T.hw _ _,ht.2.2 _ _⟩
    exact (abs_of_nonneg (le_max_left ..)).trans_le ((approximation hf hq he).2.trans
      (hf.band _ he).2)
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) ht.1

theorem more_lower (hf : Tariff W f) (ht : T.Bounded W) (hq : Q.Mesh W δ) (d : ℕ) (v : T.V) :
    T.billCap (more f Q δ) d v ≤ T.bill f v := by
  rw [billCap]
  split
  · exact sum_le_sum fun i _ => (approximation hf hq ⟨T.hw _ _,ht.2.2 _ _⟩).2
  exact sum_nonneg fun _ _ => (hf.band _ ⟨T.hw _ _,ht.2.2 _ _⟩).1

theorem more_limit (hf : Tariff W f) (ht : T.Bounded W) (h : T.FiniteMean)
    {A : ℕ → Palette} (ha : ∀ n, (A n).Mesh W (bias n)) :
    Tendsto (fun n => ∫ v, T.billCap (more f (A n) (bias n)) n v ∂T.μ)
      atTop (𝓝 (∫ v, T.bill f v ∂T.μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun v => T.degree v * W)
    (fun n => (billCap_meas (more_m hf _ _) n T).aestronglyMeasurable) (Integrable.mul_const h W)
    (fun n => Eventually.of_forall fun v => by rw [Real.norm_eq_abs];exact more_norm hf ht (ha n) n v)
    (Eventually.of_forall fun v => ?_)
  have he (i : ℕ) (_ : i ∈ T.ports v) :
      Tendsto (fun n => more f (A n) (bias n) (T.w v i)) atTop (𝓝 (f (T.w v i))) := by
    have hu n := approximation hf (ha n) (x:=T.w v i) ⟨T.hw _ _,ht.2.2 _ _⟩
    have hl := (bias_lim.const_mul 2).const_sub (f (T.w v i))
    rw [mul_zero,sub_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hu n).1) (fun n => (hu n).2)
  refine (tendsto_finsetSum _ he).congr' ?_
  exact (eventually_ge_atTop (T.degree v)).mono fun _ hn => (ite_eq_left hn).symm

end
end Bethe.Tree
