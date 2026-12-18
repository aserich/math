module
public import Bethe.Prune
public import Bethe.Bag

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-- A finite measurable palette for both kinds of real marks. -/
structure Paint where
  mark : ℝ → ℕ
  meas : Measurable mark
  small : (Set.range mark).Finite

namespace Tree
variable (T : Tree) (P : Paint)

/-- Unordered rooted observations. Each refinement remembers the previous
color and the multiset of bond colors and neighboring colors. There is
no port name or direction in the observation. -/
def code : ℕ → T.V → ℕ
  | 0, v => number (P.mark (T.b v),T.degree v)
  | n+1, v => number (code n v, bag (fun i : T.ports v =>
      (P.mark (T.w v i.val),code n (T.move v i.val))))

theorem mcode (n : ℕ) : Measurable (T.code P n) := by
  induction n with
  | zero => exact meas_discrete number ((P.meas.comp T.mb).prodMk T.mdegree)
  | succ n ih =>
    exact meas_bag (f:=fun v i => (P.mark (T.w v i),T.code P n (T.move v i))) T.mp ih
      (fun i => (P.meas.comp (T.mw i)).prodMk (ih.comp (T.mm i)))

def palette (P : Paint) (d : ℕ) : ℕ → Set ℕ
  | 0 => number '' (Set.range P.mark ×ˢ Set.Iic d)
  | n+1 => number '' (palette P d n ×ˢ
      {m : Multiset (ℕ × ℕ) | m.card ≤ d ∧ ∀ c ∈ m, c ∈ Set.range P.mark ×ˢ palette P d n})

theorem finite_palette (d r : ℕ) : (palette P d r).Finite := by
  induction r with
  | zero => exact (P.small.prod (Set.finite_Iic _)).image _
  | succ n ih => exact (ih.prod (finite_bags (P.small.prod ih) d)).image _

theorem in_palette {d : ℕ} (h : T.Cap d) (n : ℕ) (v : T.V) : T.code P n v ∈ palette P d n := by
  induction n generalizing v with
  | zero => exact ⟨(P.mark (T.b v),T.degree v),⟨Set.mem_range_self _,h v⟩,rfl⟩
  | succ n ih =>
    rw [code]
    refine ⟨_,⟨ih v,?_,?_⟩,rfl⟩
    · rw [bag_card,Fintype.card_coe];exact h v
    intro c hc
    obtain ⟨i,rfl⟩ := bag_mem.mp hc
    exact ⟨Set.mem_range_self _,ih _⟩

variable {T P} {S : Tree} {v : T.V} {u : S.V} {r s : ℕ}

theorem code_step :
    T.code P (r+1) v = S.code P (r+1) u ↔
      T.code P r v = S.code P r u ∧
      ∃ e : ↥(T.ports v) ≃ ↥(S.ports u), ∀ i,
      P.mark (T.w v i.val) = P.mark (S.w u (e i).val) ∧
      T.code P r (T.move v i.val) = S.code P r (S.move u (e i).val) := by
  rw [code,code,number_inj.eq_iff,Prod.mk.injEq,bag_equiv]
  simp only [Prod.mk.injEq]

theorem code_mono (h : T.code P s v = S.code P s u) (hr : r ≤ s) :
    T.code P r v = S.code P r u := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (code_step.mp h).1

theorem code_base (h : T.code P r v = S.code P r u) :
    P.mark (T.b v) = P.mark (S.b u) ∧ T.degree v = S.degree u :=
  Prod.mk.inj (number_inj (code_mono h (Nat.zero_le _)))

theorem star_match {A : Type*} [AddCommMonoid A] {f : T.V → ℕ → A} {g : S.V → ℕ → A}
    (h : T.code P (r+1) v = S.code P (r+1) u)
    (he : ∀ i ∈ T.ports v, ∀ j ∈ S.ports u,
      P.mark (T.w v i) = P.mark (S.w u j) →
      T.code P r (T.move v i) = S.code P r (S.move u j) → f v i = g u j) :
    T.star f v = S.star g u := by
  obtain ⟨e,hh⟩ := (code_step.mp h).2
  unfold star
  rw [← sum_attach,← sum_attach (S.ports u)]
  exact Fintype.sum_equiv e (fun i => f v i.val) (fun j => g u j.val) (fun i => he i.val i.property (e i).val (e i).property
    (hh i).1 (hh i).2)

def Known {A : Type*} (T : Tree) (P : Paint) (r : ℕ) (f : T.V → A) : Prop :=
  ∀ v u, T.code P r v = T.code P r u → f v = f u

theorem Known.factor {A : Type*} [Nonempty A] {f : T.V → A} (h : T.Known P r f) :
    ∃ g : ℕ → A, ∀ v, f v = g (T.code P r v) := by
  let g (n : ℕ) := if h : ∃ v, T.code P r v = n then f h.choose else Classical.arbitrary A
  refine ⟨g,fun v => ?_⟩
  have hh : ∃ u, T.code P r u = T.code P r v := ⟨_,rfl⟩
  rw [show g _ = _ from dite_eq_left hh];exact h _ _ hh.choose_spec.symm

theorem Known.m {A : Type*} [MeasurableSpace A] [Nonempty A] {f : T.V → A} (h : T.Known P r f) :
    Measurable f := by
  obtain ⟨g,hg⟩ := h.factor
  rw [funext hg]
  exact meas_discrete g (T.mcode P r)

theorem Known.finite {A : Type*} [Nonempty A] {f : T.V → A} (h : T.Known P r f)
    {d : ℕ} (hd : T.Cap d) : (Set.range f).Finite := by
  obtain ⟨g,hg⟩ := h.factor
  apply ((finite_palette P d r).image g).subset
  rintro _ ⟨v,rfl⟩;exact ⟨_,T.in_palette P hd r v,(hg v).symm⟩

end Tree
end
end Bethe
