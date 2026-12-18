module
public import Bethe.OrderBound

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Tree) {v : T.V} {i k d : ℕ} {f : T.V → ℝ≥0∞} {c : ℝ}

theorem mass_mono {g : T.V → ℝ≥0∞} (h : f ≤ g) (v : T.V) :
    T.mass f v ≤ T.mass g v := by
  have hh (n : ℕ) (v : T.V) (i : ℕ) : T.branch f n v i ≤ T.branch g n v i := by
    induction n generalizing v i with
    | zero => exact le_rfl
    | succ n ih =>
      rw [branch,branch]
      exact add_le_add (h _) (sum_le_sum fun _ _ => ih _ _)
  exact add_le_add (h v) (sum_le_sum (fun _ _ => iSup_mono fun n => hh n _ _))

theorem halves {f : T.V → ℝ≥0∞} (hi : i ∈ T.ports v) (h : T.mass f v ≠ ∞) :
    (T.half f v i).toReal + (T.flip (T.half f) v i).toReal = (T.mass f v).toReal := by
  rw [T.split_mass f hi] at h ⊢
  obtain ⟨hl,hr⟩ := ENNReal.add_ne_top.mp h
  exact (ENNReal.toReal_add hl hr).symm

theorem mass_real (h : T.mass f v ≠ ∞) :
    (T.mass f v).toReal = (f v).toReal +
      ∑ i ∈ T.ports v, (T.flip (T.half f) v i).toReal := by
  obtain ⟨hl,hr⟩ := ENNReal.add_ne_top.mp h
  rw [mass,ENNReal.toReal_add hl hr,star,ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hr)]

/-- On each small component, average the marks by its size. -/
def av (f : T.V → ℝ≥0∞) (k : ℕ) (v : T.V) : ℝ :=
  if T.size v < k then (T.mass f v).toReal * T.reciprocal v else 0

def transfer (f : T.V → ℝ≥0∞) (k : ℕ) (v : T.V) (i : ℕ) : ℝ :=
  if T.size v < k then (T.half f v i).toReal * T.share v i else 0

theorem mav (hf : Measurable f) (k : ℕ) : Measurable (T.av f k) :=
  Measurable.ite (measurableSet_lt T.msize measurable_const)
    ((T.mmass hf).ennreal_toReal.mul T.mreciprocal) measurable_const

theorem mtransfer (hf : Measurable f) (k i : ℕ) : Measurable (fun v => T.transfer f k v i) :=
  Measurable.ite (measurableSet_lt T.msize measurable_const)
    ((T.mhalf hf i).ennreal_toReal.mul (T.mshare i)) measurable_const

theorem mass_small (h : ∀ v, f v ≤ 1) (hs : T.size v < k) :
    T.mass f v ≠ ∞ ∧ (T.mass f v).toReal ≤ k := by
  have he := (T.mass_mono (g:=fun _ => 1) h v).trans hs.le
  exact ⟨ne_top_of_le_ne_top (by finiteness) he,
    (ENNReal.toReal_mono (by finiteness) he).trans_eq (by simp)⟩

theorem transfer_bound (h : ∀ v, f v ≤ 1) (k : ℕ) (v : T.V) (i : ℕ) (hi : i ∈ T.ports v) :
    |T.transfer f k v i| ≤ k := by
  unfold transfer
  split
  next hs =>
    obtain ⟨ht,hl⟩ := T.mass_small h hs
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (T.share_bound v i hi)).trans
      ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (T.halves hi ht) |>.trans hl)
  simp

theorem av_bound (h : ∀ v, f v ≤ 1) (k : ℕ) (v : T.V) : |T.av f k v| ≤ k := by
  unfold av
  split
  next hs =>
    rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (T.reciprocal_unit _).1)]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (T.reciprocal_unit _).2).trans
      (T.mass_small h hs).2
  simp

theorem transfer_edge (h : ∀ v, f v ≤ 1) (hs : T.size v < k) (hi : i ∈ T.ports v) :
    T.transfer f k v i - T.flip (T.transfer f k) v i =
      (T.mass f v).toReal * T.share v i - (T.flip (T.half f) v i).toReal := by
  have he : T.size (T.move v i) = T.size v := T.move_mass _ hi
  rw [transfer,flip,transfer,he,ite_eq_left hs,ite_eq_left hs]
  have h₁ := T.halves hi (T.mass_small h hs).1
  have h₂ := T.share_pair v i hi
  unfold flip at *
  rw [← h₁,show T.share (T.move v i) (T.back v i) = 1 - T.share v i by linarith only [h₂]]
  ring

theorem transfer_balance (h : ∀ v, f v ≤ 1) (k : ℕ) (v : T.V) :
    T.star (T.transfer f k) v - T.star (T.flip (T.transfer f k)) v =
      (if T.size v < k then (f v).toReal else 0) - T.av f k v := by
  by_cases hs : T.size v < k
  · have hs' : T.size v ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hs.le
    rw [star,star,← sum_sub_distrib,sum_congr rfl (fun i hi => T.transfer_edge h hs hi),
      sum_sub_distrib,← mul_sum,show (∑ i ∈ T.ports v, T.share v i) = _ from T.finite_share hs',
      ite_eq_left hs,av,ite_eq_left hs]
    linarith only [T.mass_real (T.mass_small h hs).1]
  have he (i) (hi : i ∈ T.ports v) : T.flip (T.transfer f k) v i = 0 := by
    rw [flip,transfer,show T.size (T.move v i) = T.size v from T.move_mass _ hi,ite_eq_right hs]
  have hz (i) (_ : i ∈ T.ports v) : T.transfer f k v i = 0 := ite_eq_right hs
  rw [star,star,sum_eq_zero hz,sum_eq_zero he,av,ite_eq_right hs,
    ite_eq_right hs]

theorem av_int (hf : Measurable f) (h : ∀ v, f v ≤ 1) (k : ℕ) :
    Integrable (T.av f k) T.μ :=
  int_bound (T.mav hf k) (T.av_bound h k)

theorem av_nonneg (f : T.V → ℝ≥0∞) (k : ℕ) (v : T.V) : 0 ≤ T.av f k v := by
  unfold av
  split
  · exact mul_nonneg ENNReal.toReal_nonneg (T.reciprocal_unit _).1
  exact le_rfl

theorem av_le (hm : T.FiniteMean) (hf : Measurable f) (h : ∀ v, f v ≤ 1) (k : ℕ) :
    (∫ v, T.av f k v ∂T.μ) ≤ ∫ v, (f v).toReal ∂T.μ := by
  have hi : Integrable (fun v => (f v).toReal) T.μ :=
    int_bound hf.ennreal_toReal (L:=1) fun v => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (h v)
  have ht := T.star_int hm (T.mtransfer hf k) (T.transfer_bound h k)
  have ht' := T.star_int hm (T.mflip (T.mtransfer hf k)) (fun v i hi =>
    T.transfer_bound h k _ _ (T.incidence v i hi))
  have he := integral_mono (T.av_int hf h k) (hi.sub (ht.sub ht')) (fun v => by
    simp only [Pi.sub_apply,T.transfer_balance h k v]
    split <;> linarith only [ENNReal.toReal_nonneg (a:=f v)])
  rw [integral_sub' hi (ht.sub ht'),integral_sub' ht ht',
    T.transport hm _ (T.mtransfer hf k) (T.transfer_bound h k),sub_self,sub_zero] at he
  exact he

end
end Bethe.Tree
