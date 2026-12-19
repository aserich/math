module
public import OddSpin.FanPaths

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Enumerating all paths and reading the retained tree -/
open Set
variable {N n l : ℕ} {u m : ℝ} {ms : List ℝ} {T : Shape} {S : Team}

def fanTree (e : Fin l ≃ Address N ms) : Shape :=
  fun i j => if h : i<l ∧ j<l then fork 0 (e ⟨i,h.1⟩) (e ⟨j,h.2⟩) else 0

lemma fan_at (e : Fin l ≃ Address N ms) {i j : ℕ} (hi : i<l) (hj : j<l) :
    fanTree e i j = fork 0 (e ⟨i,hi⟩) (e ⟨j,hj⟩) := dite_eq_left ⟨hi,hj⟩

lemma fan_good (e : Fin l ≃ Address N ms) (h : Ladder 0 ms) :
    Good l (fanTree e) := by
  have hn (i j) : 0 ≤ fanTree e i j := by
    unfold fanTree; split
    · exact (fork_bounds h _ _).1
    exact le_rfl
  have hs (i j) (hi : i≥l ∨ j≥l) : fanTree e i j = 0 :=
    dite_eq_right (by omega)
  constructor
  · refine ⟨hn,?_,?_,?_,?_⟩
    · intro i j
      unfold fanTree; split
      · exact (fork_bounds h _ _).2
      exact zero_le_one
    · intro i
      by_cases hi : i<l
      · rw [fan_at e hi hi,ite_eq_left hi]; exact (fork_eq h _ _).mpr rfl
      rw [ite_eq_right hi,hs i i (.inl (not_lt.mp hi))]
    · intro i j
      by_cases hij : i<l ∧ j<l
      · rw [fan_at e hij.1 hij.2,fan_at e hij.2 hij.1,fork_comm]
      rw [hs i j (by omega),hs j i (by omega)]
    intro i j k
    by_cases hij : i<l ∧ j<l
    · by_cases hk : k<l
      · rw [fan_at e hij.1 hij.2,fan_at e hij.2 hk,fan_at e hij.1 hk]
        exact fork_ultra h _ _ _
      rw [hs j k (by omega)]
      exact (min_le_right ..).trans (hn i k)
    rw [hs i j (by omega)]
    exact (min_le_left ..).trans (hn i k)
  intro i hi j hj hne
  rw [fan_at e hi hj]
  exact ((fork_bounds h _ _).2).lt_of_ne (fun he =>
    hne (congrArg Fin.val (e.injective ((fork_eq h _ _).mp he))))

abbrev Assignment (N : ℕ) (ms : List ℝ) := ℕ → Address N ms

def Matches (u : ℝ) (T : Shape) (S : Team) (v : Assignment N ms) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ ms, t ≤ T i j ↔ t ≤ fork u (v i) (v j)

def indices (e : Fin l ≃ Address N ms) (v : Assignment N ms) : ℕ → ℕ :=
  fun i => (e.symm (v i)).val

lemma indices_lt (e : Fin l ≃ Address N ms) (v : Assignment N ms) (i : ℕ) :
    indices e v i < l := (e.symm (v i)).isLt

lemma Matches.inj {v : Assignment N ms} (h : Matches 0 T (Finset.range n) v)
    (ht : Good n T) (hm : Ladder 0 ms) (h₁ : 1 ∈ ms) (e : Fin l ≃ Address N ms) :
    InjOn (indices e v) (Iio n) := by
  intro i hi j hj he
  have he' : v i = v j := e.symm.injective (Fin.ext he)
  have hh := (h i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) 1 h₁).mpr
    ((fork_eq hm _ _).mpr he').ge
  exact by_contra (fun hn => (ht.lt _ hi _ hj hn).not_ge hh)

lemma Matches.same {v : Assignment N ms} (h : Matches 0 T (Finset.range n) v)
    (e : Fin l ≃ Address N ms) :
    EqualAt n ms T (pick n (indices e v) (fanTree e)) := by
  intro t ht i hi j hj
  rw [pick_at hi hj,fan_at e (indices_lt ..) (indices_lt ..)]
  change _ ↔ t ≤ fork 0 (e (e.symm (v i))) (e (e.symm (v j)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact h i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) _ ht


end
end OddSpin.Layer
