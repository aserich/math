module
public import OddSpin.PairProfile
public import OddSpin.WalkMoments

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Writing a finite pair profile as nonnegative jumps
Repeated heights are allowed. The thermal cut at one is invisible in integrals. -/
open Set Heat Moment
variable {ms : List ℝ} {m u t : ℝ} {F : ℝ → ℝ}

inductive Rises : List ℝ → Type
  | nil : Rises []
  | push (m q : Coeff) {ms} (s : Rises ms) : Rises (m.val::ms)

def Rises.up : {ms : List ℝ} → Rises ms → ℝ → ℝ
  | _, .nil, _ => 0
  | _, .push m q s, t => (if m.val ≤ t then q.val else 0) + s.up t

def Rises.total : {ms : List ℝ} → Rises ms → ℝ
  | _, .nil => 0
  | _, .push _ q s => q.val+s.total

lemma Rises.bounds (s : Rises ms) (t : ℝ) : s.up t ∈ Icc (0:ℝ) s.total := by
  induction s with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | push m q s ih =>
    rw [up,total]
    split
    · exact ⟨add_nonneg q.property.1 ih.1,add_le_add le_rfl ih.2⟩
    exact ⟨add_nonneg le_rfl ih.1,add_le_add q.property.1 ih.2⟩

lemma Rises.before (s : Rises ms) (h : ∀ r ∈ ms, t<r) : s.up t = 0 := by
  induction s with
  | nil => rfl
  | push m q s ih =>
    rw [up,ite_eq_right (not_le.mpr (h _ List.mem_cons_self)),zero_add]
    exact ih (fun r hr => h _ (List.mem_cons_of_mem _ hr))

lemma levels_ge (h : Levels u (ms++[1])) (v : ℝ) (hv : v ∈ ms) : u ≤ v := by
  induction ms generalizing u with
  | nil => simp at hv
  | cons m ms ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h.1
    exact h.1.trans (ih h.2 hv)

def ByCuts (F : ℝ → ℝ) (u : ℝ) (ms : List ℝ) :=
  ∀ r ∈ Ico u 1, ∀ t ∈ Ico u 1, (∀ j ∈ ms, (j≤r ↔ j≤t)) → F r = F t

theorem breakdown (hF : CDF F) (hm : Levels u (ms++[1])) (hu : 0≤u)
    (he : ByCuts F u ms) (b : Coeff) (hb : b.val ≤ F u)
    (hp : ∀ t ∈ Ico u 1, (∀ r ∈ ms, t<r) → F t=b.val) :
    ∃ s : Rises ms, b.val+s.total ≤ 1 ∧ ∀ t ∈ Ico u 1, F t=b.val+s.up t := by
  induction ms generalizing u b with
  | nil =>
    refine ⟨.nil,by simpa [Rises.total] using b.property.2,fun t ht => ?_⟩
    rw [hp t ht (by simp),Rises.up,add_zero]
  | cons m ms ih =>
    have hum : u ≤ m := hm.1
    have hms : Levels m (ms++[1]) := hm.2
    let v : Coeff := ⟨m,hu.trans hum,hms.le⟩
    let w : Coeff := ⟨F m,hF.range _⟩
    let q : Coeff := ⟨F m-b.val,sub_nonneg.mpr (hb.trans (hF.mono hum)),
      (sub_le_self _ b.property.1).trans (hF.range m).2⟩
    have h₀ : b.val+q.val=w.val := add_sub_cancel _ _
    have he' : ByCuts F m ms := by
      intro r hr t ht hr'
      apply he r ⟨hum.trans hr.1,hr.2⟩ t ⟨hum.trans ht.1,ht.2⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact iff_of_true hr.1 ht.1
      exact hr' _ hj
    have hp' (t) (ht : t ∈ Ico m 1) (h : ∀ r ∈ ms,t<r) : F t=w.val := by
      apply he' t ht m ⟨le_rfl,ht.1.trans_lt ht.2⟩
      intro j hj
      exact iff_of_false (not_le.mpr (h _ hj)) (not_le.mpr (ht.1.trans_lt (h _ hj)))
    obtain ⟨s,hv,hs⟩ := ih hms (hu.trans hum) he' w le_rfl hp'
    refine ⟨.push v q s,by rw [Rises.total,←add_assoc,h₀]; exact hv,fun t ht => ?_⟩
    rw [Rises.up]
    by_cases h : m≤t
    · rw [ite_eq_left (show v.val ≤ t from h),←add_assoc,h₀,hs _ ⟨h,ht.2⟩]
    have hl := lt_of_not_ge h
    have hs' (j) (hj : j ∈ ms) := hl.trans_le (levels_ge hms _ hj)
    rw [ite_eq_right (show ¬v.val ≤ t from h),s.before hs',add_zero,add_zero]
    exact hp t ht (by simp only [List.forall_mem_cons]; exact ⟨hl,hs'⟩)

lemma decompose (ho : ordered ms) (y : Mark ms) :
    ∃ s : Rises (0::ms), s.total ≤ 1 ∧
      ∀ t ∈ Ico (0:ℝ) 1, pair (vec y) t = s.up t := by
  have hF := pair_cdf y ho
  have he : ByCuts (pair (vec y)) 0 (0::ms) := by
    intro r hr t ht he
    apply moment_reads y OneStep.sign 2
    intro j hj i hi l hl
    have hh : (j≤r ↔ j≤t) := by
      rcases List.mem_append.mp (show j ∈ (0::ms)++[1] from hj) with h|h
      · exact he j h
      simp only [List.mem_singleton] at h
      rw [h]; exact iff_of_false (not_le.mpr hr.2) (not_le.mpr ht.2)
    by_cases h : i=l <;> simp [duo,h,hi,hl,hh]
  have hp (t) (ht : t ∈ Ico (0:ℝ) 1) (h : ∀ r ∈ 0::ms,t<r) : pair (vec y) t=0 :=
    False.elim (ht.1.not_gt (h 0 List.mem_cons_self))
  simpa using breakdown hF (ms:=0::ms) (levels_of_ordered ho) le_rfl he
    ⟨0,left_mem_Icc.mpr zero_le_one⟩ (hF.range _).1 hp


end
end OddSpin.Layer
