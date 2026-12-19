module
public import OddSpin.FreshReads
public import OddSpin.LabelSet

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Every possible finite tape has positive mass
Attach the last path along the oldest representative of its closest
cluster. The height may move to the right as long as it crosses
no retained cut. -/
open Set
variable {n l i j : ℕ} {ms : List ℝ} {T U V : Shape} {σ : ℕ → ℕ}

lemma Good.subtree (h : Good l T) (hr : ∀ i < n, σ i < l) (hi : InjOn σ (Iio n)) :
    Good n (pick n σ T) := by
  refine ⟨h.1.pick_valid hr,fun i h₁ j h₂ hij => ?_⟩
  rw [pick_at h₁ h₂]
  exact h.lt _ (hr _ h₁) _ (hr _ h₂) (fun he => hij (hi h₁ h₂ he))

lemma Good.trim (h : Good l T) (hn : n≤l) : Good n (pick n id T) :=
  h.subtree (fun _ hi => hi.trans_le hn) (fun _ _ _ _ he => he)

lemma EqualAt.symm (h : EqualAt n ms T U) : EqualAt n ms U T :=
  fun _ ha _ hi _ hj => (h _ ha _ hi _ hj).symm

lemma EqualAt.trans (h : EqualAt n ms T U) (g : EqualAt n ms U V) : EqualAt n ms T V :=
  fun _ ha _ hi _ hj => (h _ ha _ hi _ hj).trans (g _ ha _ hi _ hj)

lemma same_tape : tape n ms T = tape n ms U ↔ EqualAt n ms T U := by
  refine ⟨tape_agree,fun h => ?_⟩
  funext a i j
  exact decide_eq_decide.mpr (h _ (List.get_mem ..) i i.isLt j j.isLt)

lemma further (ms : List ℝ) {v : ℝ} (hv : v<1) :
    ∃ b ∈ Ioc v 1, ∀ m ∈ ms, v<m → b<m := by
  induction ms with
  | nil => exact ⟨1,⟨hv,le_rfl⟩,by simp⟩
  | cons m ms ih =>
    obtain ⟨b,hb,h⟩ := ih
    rcases lt_or_ge v m with h₁|h₁
    · obtain ⟨a,ha,ha'⟩ := exists_between h₁
      refine ⟨min a b,⟨lt_min ha hb.1,(min_le_right ..).trans hb.2⟩,?_⟩
      intro u hu h'
      rcases List.mem_cons.mp hu with rfl|hu
      · exact (min_le_left ..).trans_lt ha'
      exact (min_le_right ..).trans_lt (h u hu h')
    exact ⟨b,hb,by
      intro u hu h'
      rcases List.mem_cons.mp hu with rfl|hu
      · exact False.elim (h'.not_ge h₁)
      exact h u hu h'⟩

lemma Good.parent (ht : Good (n+1) T) (hn : 0<n) :
    ∃ i < n, born (pick n id T) i ≤ T n i ∧ ∀ j < n, T n j ≤ T n i := by
  classical
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range n) (T n)
    (Finset.nonempty_range_iff.mpr hn.ne')
  let A := (Finset.range n).filter (fun k => T n k = T n j)
  have hA : A.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  let i := A.min' hA
  obtain ⟨hi,hij⟩ := Finset.mem_filter.mp (A.min'_mem hA)
  have hi' : i < n := Finset.mem_range.mp hi
  have hh (k) (hk : k<n) : T n k ≤ T n i := (hmax _ (Finset.mem_range.mpr hk)).trans_eq hij.symm
  refine ⟨i,hi',?_,hh⟩
  by_cases h : i=0
  · rw [h]; simpa [born] using ht.nn n 0
  have : Nonempty (Fin i) := ⟨⟨0,Nat.pos_of_ne_zero h⟩⟩
  apply ciSup_le
  intro k
  have hk := k.isLt.trans hi'
  rw [pick_at hi' hk]
  change T i k ≤ T n i
  by_contra! h'
  have he : T n k = T n j := ((hh k hk).antisymm (ht.lift le_rfl h'.le)).trans hij
  exact k.isLt.not_ge (A.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,he⟩))



lemma Good.extensions (ht : Good (n+1) T) (hn : 0<n) (ms : List ℝ) :
    ∃ i < n, ∃ b ∈ Ioc (T n i) 1, ∀ t ∈ Ioc (T n i) b,
      EqualAt (n+1) ms (add (pick n id T) n i t) T := by
  obtain ⟨i,hi,hb,hmax⟩ := ht.parent hn
  obtain ⟨b,hb',hu⟩ := further ms (ht.lt n (by omega) i (by omega) hi.ne')
  refine ⟨i,hi,b,hb',fun t h₁ m hm => ?_⟩
  have he (j) (hj : j<n) :
      m ≤ min (pick n id T i j) (max (born (pick n id T) i) t) ↔ m ≤ T n j := by
    rw [max_eq_right (hb.trans h₁.1.le),pick_at hi hj,le_min_iff]
    refine ⟨fun ⟨h,h'⟩ => ht.lift (le_of_not_gt (fun hm' => (hu _ hm hm').not_ge
      (h'.trans h₁.2))) h, fun h => ?_⟩
    exact ⟨ht.lift ((h.trans (hmax _ hj)).trans_eq (ht.comm n i)) h,
      h.trans ((hmax _ hj).trans h₁.1.le)⟩
  intro j hj k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|rfl
  · rw [add_old hj.ne hk.ne,pick_at hj hk]; rfl
  · rw [add_rev hj.ne,ht.comm j k]; exact he _ hj
  · rw [add_new hk.ne]; exact he _ hk
  simp [add,ht.refl hk]

end
end OddSpin.Layer
