module
public import Bethe.Network
public import Bethe.Cube

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

open Labels
abbrev Hue := ℕ → ℝ
abbrev colors : Measure Hue := Measure.infinitePi (fun _ => unitLaw)

theorem sample_inj : ∀ᵐ z ∂colors, Function.Injective z := by
  suffices ∀ᵐ z ∂colors, ∀ i j, z i = z j → i = j from this.mono fun _ h _ _ => h _ _
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  let s : Finset ℕ := {i,j}
  have hp : MeasurePreserving (fun z : Hue => s.restrict z) colors (cube ↥s) :=
    ⟨s.measurable_restrict,Measure.infinitePi_map_restrict _⟩
  filter_upwards [hp.quasiMeasurePreserving.ae distinct] with z hz h
  exact congrArg Subtype.val (hz (a₁:=⟨i,by simp [s]⟩) (a₂:=⟨j,by simp [s]⟩) h)

theorem thin {e : ℕ → ℕ} (h : Function.Injective e) :
    MeasurePreserving (fun z : Hue => z ∘ e) colors colors :=
  ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => unitLaw) h⟩

/-- Tie breaking is needed to define moves everywhere. It disappears
almost surely when comparing two enumerations. -/
def earlier (z : Hue) (i j : ℕ) := z i < z j ∨ z i = z j ∧ i < j

variable {z y : Hue}

theorem earlier_trans (h : earlier z i j) (h' : earlier z j k) : earlier z i k := by
  rcases h with h | ⟨h,hh⟩ <;> rcases h' with h' | ⟨h',hh'⟩
  · exact .inl (h.trans h')
  · exact .inl (h.trans_eq h')
  · exact .inl (h.trans_lt h')
  · exact .inr ⟨h.trans h',hh.trans hh'⟩

theorem earlier_total (h : i ≠ j) (z : Hue) : earlier z i j ∨ earlier z j i := by
  rcases lt_trichotomy (z i) (z j) with he|he|he
  · exact .inl (.inl he)
  · rcases lt_or_gt_of_ne h with hh|hh
    · exact .inl (.inr ⟨he,hh⟩)
    · exact .inr (.inr ⟨he.symm,hh⟩)
  · exact .inr (.inl he)

theorem earlier_lt (hz : Function.Injective z) : earlier z i j ↔ z i < z j :=
  ⟨fun h => h.elim id fun e => (e.2.ne (hz e.1)).elim,.inl⟩

def rank (a : Net c W) (z : Hue) (i j : ℕ) := ((a.near i).filter fun k => earlier z k j).card

theorem rank_lt (hj : j ∈ a.near i) (h : earlier z j k) : a.rank z i j < a.rank z i k := by
  apply card_lt_card
  refine ⟨fun _ hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,earlier_trans (mem_filter.mp hl).2 h⟩,
    fun he => ?_⟩
  have hn := (mem_filter.mp (he (mem_filter.mpr ⟨hj,h⟩))).2
  simp [earlier] at hn

theorem rank_inj (a : Net c W) (z : Hue) (i : ℕ) :
    Set.InjOn (a.rank z i) ↑(a.near i) := by
  intro j hj k hk he
  by_contra hn
  rcases earlier_total hn z with h|h
  · exact (rank_lt hj h).ne he
  · exact (rank_lt hk h).ne he.symm

theorem mrank (i j : ℕ) : Measurable fun v : Net c W × Hue => v.1.rank v.2 i j := by
  apply meas_discrete card
  apply meas_filter ((mnear i).comp measurable_fst)
  intro k
  have ht (r : ℕ) : Measurable (fun v : Net c W × Hue => v.2 r) :=
    (measurable_pi_apply r).comp measurable_snd
  exact (measurableSet_lt (ht k) (ht j)).union
    ((measurableSet_eq_fun (ht k) (ht j)).inter (MeasurableSet.const _))

namespace Iso
variable (E : Iso a b)

theorem local_inj (hi : i ∈ E.dom) : Set.InjOn E.e ↑(a.near i) :=
  E.inj.mono (E.closed _ hi)

theorem ranks (hz : Function.Injective z) (hy : Function.Injective y)
    (h : ∀ t ∈ E.dom, z t = y (E.e t)) (hi : i ∈ E.dom) (hj : j ∈ E.dom) :
    a.rank z i j = b.rank y (E.e i) (E.e j) := by
  unfold rank
  rw [← E.adj i hi,filter_image,card_image_of_injOn ((E.local_inj hi).mono
    (show (↑(_ : Finset ℕ) : Set ℕ) ⊆ ↑(a.near i) from fun _ hm => (mem_filter.mp hm).1))]
  congr 1
  apply filter_congr
  intro k hk
  rw [earlier_lt hz,earlier_lt hy,h k (E.closed _ hi k hk),h j hj]

/-- Couple the labels of two isomorphic components without extending
the isomorphism to a permutation of all indices. -/
def left (t : ℕ) := if t ∈ E.dom then 2 * E.e t else 2*t+1
def right (t : ℕ) := 2*t

theorem left_inj : Function.Injective E.left := by
  intro j k
  unfold left
  split <;> split <;> intro he
  · exact E.inj ‹_› ‹_› (by omega)
  all_goals omega

theorem right_inj : Function.Injective right := by
  intro j k
  unfold right
  omega

theorem couple (z : Hue) : ∀ t ∈ E.dom, (z ∘ E.left) t = (z ∘ right) (E.e t) := by
  intro t ht
  simp [left,right,ht]

end Iso
end
end Bethe.Net
