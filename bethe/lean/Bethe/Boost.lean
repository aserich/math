module
public import Bethe.ShortValue

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-- Simultaneous finite rounding of field and bond marks, always
upwards. In particular every bond weight becomes strictly positive. -/
structure Boost (W δ : ℝ) where
  f : ℝ → ℝ
  hm : Measurable f
  small : (Set.range f).Finite
  good : ∀ x, 0 < f x
  close : ∀ x ∈ Set.Icc (0:ℝ) W, x ≤ f x ∧ f x < x+δ

variable {c W δ ε a L : ℝ} {d r s k i : ℕ} {P : Paint} {Q : Palette} {T : Tree}
    {x : T.V → ℝ} (R : Boost W δ)


theorem boost_exists (P : Paint) (hW : 0 ≤ W) (hδ : 0 < δ) :
    ∃ (R : Boost W δ) (A : Paint), ∀ x ∈ Set.Icc (0:ℝ) W, A.mark (R.f x) = P.mark x := by
  obtain ⟨B,hB⟩ := fine_exists W (half_pos hδ)
  have he : (P.join B).Fine W (δ/2) :=
    fun x hx y hy h => hB x hx y hy (Prod.mk.inj (number_inj h)).2
  obtain ⟨Q,hQ,h⟩ := he.extend hW
  refine ⟨⟨fun x => Q.eval x + δ/2,Q.meas_eval.add_const _,
    (Q.small.image (fun i => Q.read i+δ/2)).subset ?_,?_,?_⟩,
    P.pre (·-δ/2) (measurable_id.sub_const _),?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨Q.mark y,Set.mem_range_self _,rfl⟩
  · intro y
    exact add_pos_of_nonneg_of_pos (h.bounds _).1 (half_pos hδ)
  · intro y hy
    have hh := abs_lt.mp (h.near y hy)
    constructor <;> linarith
  intro y hy
  change P.mark (Q.eval y+δ/2-δ/2) = P.mark y
  rw [add_sub_cancel_right]
  have hx := h.same y hy
  rw [hQ] at hx
  exact (Prod.mk.inj (number_inj hx)).1

theorem finite_exact {s : Set ℝ} (hs : s.Finite) :
    ∃ Q : Palette, Q.eval 0 = 0 ∧ ∀ x ∈ s, Q.eval x = x := by
  let A := insert 0 s
  have ha : A.Finite := hs.insert 0
  let : Finite A := ha
  let m (x : ℝ) := if h : x ∈ A then number (⟨x,h⟩ : A) else 0
  have hm : Measurable m := by
    refine measurable_to_countable' (fun n => ?_)
    by_cases hn : n = 0
    · have h : m ⁻¹' {n} = Aᶜ ∪ (A ∩ (m ⁻¹' {n})) := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx,m,hn]
      rw [h]
      exact ha.measurableSet.compl.union (ha.subset Set.inter_subset_left).measurableSet
    exact (ha.subset (show m ⁻¹' {n} ⊆ A by
      intro x hx;by_contra he;simp [m,he,Ne.symm hn] at hx)).measurableSet
  have hr : (Set.range m).Finite := by
    apply ((Set.finite_range (number (A:=A))).insert 0).subset
    rintro _ ⟨x,rfl⟩
    by_cases h : x ∈ A
    · exact .inr ⟨⟨x,h⟩,by simp [m,h]⟩
    exact .inl (by simp [m,h])
  let g := Function.extend (number (A:=A)) (fun y => y.val) (fun _ => 0)
  let Q : Palette := ⟨⟨m,hm,hr⟩,g⟩
  have ht (x : ℝ) (hx : x ∈ A) : Q.eval x = x := by
    change g (m x) = x
    unfold m
    rw [dite_eq_left hx]
    exact number_inj.extend_apply _ _ _
  exact ⟨Q,ht 0 (Set.mem_insert _ _),fun x hx => ht x (.inr hx)⟩

namespace Tree
def boost (T : Tree) := T.change R.f R.f R.hm R.hm (fun x _ => (R.good x).le)
  (fun x _ => (R.good x).le)

theorem boost_bounded (hW : T.Bounded W) (hδ : δ ≤ 1) : (T.boost R).Bounded (W+1) := by
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) W) : R.f x ≤ W+1 :=
    (R.close x hx).2.le.trans (add_le_add hx.2 hδ)
  exact ⟨add_nonneg hW.1 zero_le_one,fun v => hh _ ⟨T.hb _,hW.2.1 v⟩,
    fun v i => hh _ ⟨T.hw _ _,hW.2.2 v i⟩⟩

theorem boost_box (hW : T.Bounded W) (hd : T.Cap d) (hδ : δ ≤ 1) :
    ∃ (Q : Palette) (L : ℝ), Q.eval 0 = 0 ∧ (T.boost R).Box Q d (W+1) L := by
  obtain ⟨Q,h0,hq⟩ := finite_exact R.small
  obtain ⟨L,hL⟩ := (R.small.image (fun x => |log x|)).bddAbove
  exact ⟨Q,max 0 L,h0,boost_bounded R hW hδ,
    ⟨fun _ => hq _ (Set.mem_range_self _),fun _ _ => hq _ (Set.mem_range_self _)⟩,
    hd,le_max_left _ _,fun _ _ _ =>
      ⟨R.good _,(hL (Set.mem_image_of_mem _ (Set.mem_range_self _))).trans (le_max_right _ _)⟩⟩

end Tree
end
end Bethe
