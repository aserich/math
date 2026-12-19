module
public import OddSpin.TreeLaw

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Probability of joining a branch

A ball already containing b leaves gets mass (b−t)/n. There is
exactly one leaf in it with birth before t. -/

variable {T : Shape} {i j l n : ℕ} {s t u : ℝ}

open Classical in
def yes (p : Prop) : ℝ := if p then 1 else 0
@[simp] lemma yes_of {p : Prop} (h : p) : yes p = 1 := by simp [yes,h]
@[simp] lemma no_of {p : Prop} (h : ¬p) : yes p = 0 := by simp [yes,h]
lemma yes_and (p q : Prop) : yes (p ∧ q) = yes p * yes q := by
  by_cases h : p
  · rw [yes_of h,one_mul,and_iff_right h]
  · rw [no_of h,zero_mul,no_of (fun hh => h hh.1)]
lemma yes_bd (p : Prop) : |yes p| ≤ 1 := by by_cases h : p <;> simp [yes,h]
lemma yes_meas {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop} (h : MeasurableSet {x | p x}) :
    Measurable (fun x => yes (p x)) :=
  Measurable.ite h measurable_const measurable_const

lemma yes_integral {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop} (μ : Measure Ω)
    (h : MeasurableSet {x | p x}) : (∫ x, yes (p x) ∂μ) = μ.real {x | p x} := by
  rw [← integral_indicator_one h]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change yes (p x) = _
    by_cases hp : p x
    · rw [yes_of hp,indicator_of_mem (show x ∈ {x | p x} from hp)]; rfl
    · rw [no_of hp,indicator_of_notMem (show x ∉ {x | p x} from hp)])

lemma yes_height (ht : t ∈ Icc (0:ℝ) 1) : (∫ u, yes (t ≤ u) ∂unit) = 1-t := by
  rw [yes_integral (p:=fun u => t ≤ u) _ measurableSet_Ici]
  change unit.real (Ici t) = _
  rw [unit,measureReal_restrict_apply measurableSet_Ici]
  have hle : Ioc t 1 ⊆ Ici t ∩ Ioc (0:ℝ) 1 := fun _ h =>
    ⟨h.1.le,ht.1.trans_lt h.1,h.2⟩
  have hge : Ici t ∩ Ioc (0:ℝ) 1 ⊆ Icc t 1 := fun _ h => ⟨h.1,h.2.2⟩
  apply le_antisymm
  · exact (measureReal_mono hge (by simp [Real.volume_Icc])).trans_eq (by rw [Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr ht.2)])
  · exact (show 1-t = volume.real (Ioc t 1) by
      rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr ht.2)]).trans_le (measureReal_mono hle (measure_ne_top_of_subset hge (by simp [Real.volume_Icc])))

def ball (n : ℕ) (T : Shape) (j : ℕ) (t : ℝ) :=
  (∑ i ∈ Finset.range n, yes (t ≤ T i j)) - t

lemma ball_step (hj : j < n) : ball (n+1) (add T n i u) j t =
    ball n T j t + yes (t ≤ add T n i u n j) := by
  rw [ball,ball,Finset.sum_range_succ,add_sub_right_comm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [add_old (Finset.mem_range.mp hk).ne hj.ne]

lemma Valid.elder (hT : Valid n T) (hj : j < n) (ht : t ∈ Ioc (0:ℝ) 1) :
    ∃ l < n, t ≤ T l j ∧ born T l < t ∧
      ∀ i, t ≤ T i j → i ≠ l → t ≤ born T i := by
  have h : ∃ i, t ≤ T i j := ⟨j,(hT.refl hj).symm ▸ ht.2⟩
  let l := Nat.find h
  have h₁ : t ≤ T l j := Nat.find_spec h
  refine ⟨l,(Nat.find_min' h (ht.2.trans_eq (hT.refl hj).symm)).trans_lt hj,h₁,?_,?_⟩
  · apply born_lt ht.1
    intro k hk
    by_contra! hc
    rw [hT.comm] at hc
    exact (Nat.find_min h hk) (hT.lift hc h₁)
  · intro i hi hi'
    have ha : l < i := lt_of_le_of_ne (Nat.find_min' h hi) (Ne.symm hi')
    exact (hT.lift hi (h₁.trans_eq (hT.comm _ _))).trans (born_ge ha)

lemma fresh_ball (hT : Valid n T) (hj : j < n) (ht : t ∈ Icc (0:ℝ) 1) :
    fresh n T (fun U => yes (t ≤ U n j)) = ball n T j t := by
  rcases ht.1.eq_or_lt with ht₀|ht₀
  · subst t
    rw [fresh_congr (g:=fun _ => 1) (fun i _ u hu => yes_of ((hT.add_valid i hu).nn _ _)),
      fresh_const,ball]
    simp [hT.nn]
  obtain ⟨l,hl,h₁,h₂,h₃⟩ := hT.elder hj ⟨ht₀,ht.2⟩
  rw [fresh,ball,show (∑ i ∈ Finset.range n, yes (t ≤ T i j)) - t =
    ∑ i ∈ Finset.range n, (yes (t ≤ T i j) - if l=i then t else 0) by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr hl)]]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [add_new hj.ne,le_min_iff,le_max_iff]
  by_cases he : l=i
  · subst i
    simp only [h₁,true_and,not_le.mpr h₂,false_or,yes_height ht,yes_of,ite_true]
  rw [ite_eq_right he,sub_zero]
  by_cases h : t ≤ T i j
  · simp [h,h₃ i h (Ne.symm he)]
  · simp [h]

lemma fresh_scale (n : ℕ) (T : Shape) (c : ℝ) (f : Shape → ℝ) :
    fresh n T (fun U => c*f U) = c*fresh n T f := by
  simp [fresh,integral_const_mul,Finset.mul_sum]

lemma fresh_sum {ι : Type} (n : ℕ) (T : Shape) (s : Finset ι) (f : ι → Shape → ℝ)
    (hf : ∀ i, Measurable (f i)) {C : ℝ} (hb : ∀ i U, |f i U| ≤ C) :
    fresh n T (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, fresh n T (f i) := by
  unfold fresh
  rw [Finset.sum_comm (s:=s)]
  refine Finset.sum_congr rfl fun j _ => integral_finsetSum s fun i _ => ?_
  have h : Measurable (fun u => add T n j u) :=
    (add_meas _ _).comp (measurable_const.prodMk measurable_id)
  exact bounded ((hf i).comp h) (fun _ => hb _ _)

lemma fresh_add {f g : Shape → ℝ} {A B : ℝ} (n : ℕ) (T : Shape)
    (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ U, |f U| ≤ A) (hb : ∀ U, |g U| ≤ B) :
    fresh n T (fun U => f U+g U) = fresh n T f + fresh n T g := by
  unfold fresh
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Measurable (fun u => add T n j u) :=
    (add_meas _ _).comp (measurable_const.prodMk measurable_id)
  exact integral_add (bounded (hf.comp h) (fun _ => ha _))
    (bounded (hg.comp h) (fun _ => hb _))

end
end OddSpin.Tree
