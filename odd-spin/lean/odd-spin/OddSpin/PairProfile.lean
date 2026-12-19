module
public import OddSpin.Removal
public import OddSpin.WeakLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The finite cumulative overlap profile -/
open Set Heat Moment OneStep
variable {m t : ℝ} {ms : List ℝ} {X : Type}

lemma avg_square (P : Law X) (f : X → ℝ) : (P.avg f)^2 ≤ P.avg (fun x => f x^2) := by
  have h := P.mono (f:=fun x => 2*P.avg f*f x-(P.avg f)^2) (g:=fun x => f x^2)
    (fun i => by nlinarith [sq_nonneg (f (P.val i)-P.avg f)])
  rw [Law.sub,Law.const,Law.scale] at h
  linarith

lemma test_one_duo (x : Tower X ms) (hm : Allowed ms) {i : ℕ} (hi : i<2)
    (t : ℝ) (f : ℕ → X → ℝ) : test x (duo t) {i} f = mean x (f i) := by
  rw [← test_single x hm (duo_valid (left_mem_Icc.mpr zero_le_one)) hi f]
  apply test_congr
  · simp [duo]
  · simp

lemma two_node (x : Tower X (m::ms)) (f : X → ℝ) (hm : Allowed (m::ms)) (t : ℝ) :
    moment x f 2 (duo t) =
      if m ≤ t then (kids x).avg (fun y => moment y f 2 (duo t)) else (mean x f)^2 := by
  by_cases h : m ≤ t
  · have hs : parts (duo t) m (Finset.range 2) = {Finset.range 2} := by
      apply parts_single _ (Finset.nonempty_range_iff.mpr (by decide))
      simp only [Finset.mem_range]
      intro i hi j hj
      simp [duo,hi,hj]
      split <;> first | exact h | exact hm.head
    rw [ite_eq_left h,moment,test,hs,Finset.prod_singleton]; rfl
  · have hs : parts (duo t) m (Finset.range 2) = {{1},{0}} := by
      norm_num [parts,cell,Finset.range_add_one,Finset.filter_insert,Finset.filter_singleton,duo,hm.head,h]
    rw [ite_eq_right h,moment,test,hs]
    simp only [Finset.prod_insert (show ({1}:Team) ∉ ({ {0} }:Teams) by simp),
      Finset.prod_singleton,test_one_duo _ hm.tail (by decide : 1<2),
      test_one_duo _ hm.tail (by decide : 0<2),mean]
    rw [_root_.sq]

lemma sq_mean_le (x : Tower X ms) (f : X → ℝ) (hm : Allowed ms) (t : ℝ) :
    (mean x f)^2 ≤ moment x f 2 (duo t) := by
  induction ms with
  | nil => simp [moment,mean,test,Finset.range_add_one]
  | cons m ms ih =>
    rw [two_node x f hm]
    split
    · exact (avg_square (kids x) (fun y => mean y f)).trans
        ((kids x).mono (fun _ => ih _ hm.tail))
    exact le_rfl

lemma two_mono (x : Tower X ms) (f : X → ℝ) (hm : Allowed ms) :
    Monotone (fun t => moment x f 2 (duo t)) := by
  induction ms with
  | nil => intro s t _; rfl
  | cons m ms ih =>
    intro s t h
    by_cases hs : m ≤ s
    · simp only [two_node x f hm,ite_eq_left hs,ite_eq_left (hs.trans h)]
      exact Law.mono _ (fun _ => ih _ hm.tail h)
    simp only [two_node x f hm s,ite_eq_right hs]
    exact sq_mean_le x f hm t

lemma pair_cdf (x : Mark ms) (hm : ordered ms) : CDF (pair (vec x)) := by
  have h := (levels_of_ordered hm).ok
  exact ⟨⟨(vec_cube x).meas 0,fun t =>
    ⟨(sq_nonneg _).trans (sq_mean_le x sign h t),
      (le_abs_self _).trans ((vec_cube x).bd _ _)⟩⟩,two_mono x sign h⟩

lemma duo_good (ht : t ∈ Ico (0:ℝ) 1) : Good 2 (duo t) :=
  ⟨duo_valid ⟨ht.1,ht.2.le⟩,fun i hi j hj he => by simp [duo,hi,hj,he,ht.2]⟩


end
end OddSpin.Layer
