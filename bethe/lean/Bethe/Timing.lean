module
public import Bethe.WaveBound

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

structure Timing (T : Tree) where
  stamp : T.V → ℕ → ℝ
  meas : T.Messages stamp
  rev : ∀ v, ∀ i ∈ T.ports v, T.flip stamp v i = stamp v i

variable {T : Tree} {N n m r i j R s d k : ℕ} {v : T.V}
    {a b c W t δ ε p q : ℝ} (L : T.Timing)

namespace Timing

def stage (N : ℕ) (p : ℝ) : T.Omit N where
  drop v i := T.keep N v i ∧ L.stamp v i < p
  test i := (T.keep_m N i).inter (measurableSet_lt (L.meas i) measurable_const)
  rev v i hi := and_congr (T.keep_rev N v i hi)
    (Iff.of_eq (congrArg (· < p) (L.rev v i hi).symm))
  low _ _ _ h := h.1.1

theorem ordered (N : ℕ) (h : p ≤ q) : (L.stage N q).includes (L.stage N p) :=
  fun _ _ _ e => ⟨e.1,e.2.trans_le h⟩

def waveMask (N : ℕ) (p q : ℝ) := (L.stage N p).switched (L.stage N q)

theorem switch_iff : (L.waveMask N p q).use v i ↔
    T.keep N v i ∧ L.stamp v i ∈ Set.Ico p q := by
  change (T.keep N v i ∧ L.stamp v i < q) ∧ ¬(T.keep N v i ∧ L.stamp v i < p) ↔ _
  exact ⟨fun h => ⟨h.1.1,le_of_not_gt (fun e => h.2 ⟨h.1.1,e⟩),h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩,fun e => h.2.1.not_gt e.2⟩⟩

def marks : ℕ → T.V → ℕ → Finset ℝ
  | 0 => fun _ _ => ∅
  | r+1 => fun v i => insert (L.stamp v i)
      (((T.ports (T.move v i)).erase (T.back v i)).biUnion fun j => marks r (T.move v i) j)

def others (r : ℕ) (v : T.V) (i : ℕ) : Finset ℝ :=
  ((T.ports v).erase i).biUnion (L.marks r v)

/-- Only comparison with the central edge on its own side is used. -/
def Regular : Prop :=
  (∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, 0 < L.stamp v i) ∧
  ∀ r, ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, L.stamp v i ∉ L.others r v i

theorem nearby (h : (L.waveMask N p q).near r v i) :
    ∃ t ∈ L.marks r v i, t ∈ Set.Ico p q := by
  induction r generalizing v i with
  | zero => exact False.elim h
  | succ r ih =>
    rw [marks]; dsimp only
    rcases h with h|⟨j,hj,h⟩
    · exact ⟨_,mem_insert_self ..,(L.switch_iff.mp h).2⟩
    obtain ⟨t,ht,he⟩ := ih h
    exact ⟨_,mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,ht⟩),he⟩

theorem clears (r N : ℕ) (h : L.stamp v i ∉ L.others r v i) :
    ∃ e > 0, ∀ p q : ℝ, q-p ≤ e → (L.waveMask N p q).use v i →
      (L.waveMask N p q).clear r v i := by
  have hh : ∃ e > 0, ∀ t ∈ L.others r v i, e ≤ |L.stamp v i - t| := by
    rcases (L.others r v i).eq_empty_or_nonempty with he|he
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨z,hz,hl⟩ := exists_min_image (L.others r v i) (fun t => |L.stamp v i - t|) he
    exact ⟨|L.stamp v i - z|,abs_pos.mpr (sub_ne_zero.mpr (fun e => h (e.symm ▸ hz))),hl⟩
  obtain ⟨e,he,hh⟩ := hh
  refine ⟨e,he,fun p q hp ha j hj h₁ => ?_⟩
  obtain ⟨t,ht,h₀,h₂⟩ := L.nearby h₁
  obtain ⟨h₃,h₄⟩ := (L.switch_iff.mp ha).2
  exact (hh t (mem_biUnion.mpr ⟨j,hj,ht⟩)).not_gt (abs_lt.mpr
    ⟨by linarith only [hp,h₀,h₂,h₃],by linarith only [hp,h₀,h₄]⟩)

end Timing
end
end Bethe.Tree
