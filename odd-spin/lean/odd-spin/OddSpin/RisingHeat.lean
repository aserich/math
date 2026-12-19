module
public import OddSpin.Rises

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Evaluating the Gaussian site on a finite cumulative overlap profile -/

open Set Heat Moment
variable {ms : List ℝ} {F : ℝ → ℝ} {c b u r : ℝ}

lemma inside_unit : ∀ᵐ t ∂Replica.unit, t ∈ Ico (0:ℝ) 1 := by
  unfold Replica.unit
  filter_upwards [ae_restrict_mem measurableSet_Ioc,Measure.ae_ne _ 1] with t ht hn
  exact ⟨ht.1.le,lt_of_le_of_ne ht.2 hn⟩

lemma hit_level (m : Coeff)
    (h : ∀ t ∈ Ico (0:ℝ) 1, t < m.val → c*F t ≤ r)
    (h' : ∀ t ∈ Ico (0:ℝ) 1, m.val < t → r < c*F t) :
    Heat.law 1 c F r = m.val := by
  have he := plateau_integral m 1 (fun z => 1-z)
  suffices Heat.law 1 c F r = ∫ t, 1-Replica.plateau m 1 t ∂Replica.unit by
    rw [this,he]; ring
  refine integral_congr_ae ?_
  have hn : ∀ᵐ t ∂Replica.unit, t ≠ m.val := by unfold Replica.unit; exact Measure.ae_ne _ _
  filter_upwards [inside_unit,hn] with t ht ht'
  rcases lt_or_gt_of_ne ht' with ht'|ht'
  · simp [levels,flag,Replica.plateau,ht'.not_gt,h t ht ht']
  simp [levels,flag,Replica.plateau,ht',(h' t ht ht').not_ge]

def Rises.run (c : ℝ) : {ms : List ℝ} → Rises ms → Leaf
  | _,.nil => terminal
  | _,.push m q s => (s.run c).step m (c*q.val)

lemma Rises.sweep (s : Rises ms) (hc : 0 ≤ c) (hms : Levels u (ms++[1]))
    (hb : b + s.total ≤ 1)
    (he : ∀ t ∈ Ico (0:ℝ) 1, F t ≤ b+s.up t)
    (he' : ∀ t ∈ Ico (0:ℝ) 1, u ≤ t → F t = b+s.up t) :
    ∃ U, Run (Heat.law 1 c F) U (c*b) c ∧ U c=terminal ∧
      U (c*b) = (s.run c).shift ((c-c*(b+s.total))/2) := by
  induction s generalizing u b with
  | nil =>
    have hb' : c*b ≤ c := mul_le_of_le_one_right hc (by simpa [total] using hb)
    have hf : Flat (Heat.law 1 c F) (c*b) c full := by
      intro r hr
      apply hit_level
      · intro t ht _
        exact (mul_le_mul_of_nonneg_left (by simpa [up] using he t ht : F t ≤ b) hc).trans hr.1.le
      · exact fun t ht h => (ht.2.not_ge h.le).elim
    refine ⟨_,Run.of_flat full terminal hf,by simp,?_⟩
    simp only [run,total,add_zero,Leaf.path]
    exact end_step (sub_nonneg.mpr hb')
  | @push m q ms s ih =>
    have hm : u ≤ m := hms.1
    have hg : Levels m.val (ms++[1]) := hms.2
    have h₁ (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (h : t<m) : F t ≤ b := by
      have hl (j) (hj : j ∈ ms) := h.trans_le (levels_ge hg _ hj)
      simpa only [up,ite_eq_right h.not_ge,s.before hl,add_zero] using he t ht
    have h₂ (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (h : m.val ≤ t) : F t=b+q.val+s.up t := by
      rw [he' t ht (hm.trans h),up,ite_eq_left h,add_assoc]
    have h₃ (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : F t ≤ b+q.val+s.up t := by
      rcases lt_or_ge t m.val with h|h
      · exact (h₁ _ ht h).trans (by linarith [q.property.1,(s.bounds t).1])
      exact (h₂ _ ht h).le
    rw [total,←add_assoc] at hb
    obtain ⟨U,hU,ht,hz⟩ := ih hg hb h₃ h₂
    let a := c*(b+q.val)
    have h₄ : c*b ≤ a := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right q.property.1) hc
    have h₅ : a ≤ c := mul_le_of_le_one_right hc ((le_add_of_nonneg_right
      ((s.bounds 0).1.trans (s.bounds 0).2)).trans hb)
    have hf : Flat (Heat.law 1 c F) (c*b) a m := by
      intro r hr
      refine hit_level m (fun t ht h => (mul_le_mul_of_nonneg_left (h₁ _ ht h) hc).trans hr.1.le) ?_
      intro t ht h
      rw [h₂ _ ht h.le]
      exact hr.2.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (s.bounds t).1) hc)
    refine ⟨_,(Run.of_flat m (U a) hf).join hU (by simp [a]),?_,?_⟩
    · rw [ite_eq_right h₅.not_gt,ht]
    · have he₀ : (if c*b<a then (U a).path m a (c*b) else U (c*b)) =
          (U a).step m (c*q.val) := by
        rw [show c*q.val=a-c*b by unfold a; ring]
        rcases h₄.eq_or_lt with h|h
        · simp [h]
        rw [ite_eq_left h]; rfl
      rw [he₀,show U a=_ from hz,Leaf.shift_step,run,total,←add_assoc]

lemma exact_run {B : ℝ → ℝ} {U : ℝ → Leaf} (hc : 0≤c)
    (h : CDF B) (hu : Run B U 0 c) (ht : U c=terminal) :
    site c B = (U 0).F 0 := by
  apply tendsto_nhds_unique (h.tendsto_site hc)
  apply limit_estimate (by simpa only [zero_div] using (h.approx hc).div_const 2 :
    Tendsto (fun n => dist₁ 0 c (quant n B) B / 2) atTop (𝓝 0))
  intro n
  obtain ⟨hr,he⟩ := solved (h.stairs n) hc
  exact hr.value_le (h.stairs n).toProfile h.toProfile hu hc (he.trans ht.symm) 0

lemma Rises.site_eq (s : Rises (0::ms)) (ho : ordered ms) (hc : 0≤c)
    (y : Mark ms) (hb : s.total ≤ 1)
    (he : ∀ t ∈ Ico (0:ℝ) 1, pair (vec y) t = s.up t) :
    site c (Heat.law 1 c (pair (vec y))) - c/2 =
      (s.run c).F 0 - c*s.total/2 := by
  obtain ⟨U,hU,hV,h₁⟩ := s.sweep (b:=0) (F:=pair (vec y)) hc (levels_of_ordered ho)
    (by simpa using hb) (fun t ht => by simp [he t ht]) (fun t ht _ => by simp [he t ht])
  rw [mul_zero] at hU h₁
  rw [exact_run hc ((pair_cdf y ho).law 1 c) hU hV,h₁]
  simp only [Leaf.shift]; ring


end
end OddSpin.Layer
