module
public import Bethe.Network
public import Bethe.Routes

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}


/-! Each reduced port word is a vertex of the incidence tree.
We can number all words at once. The graph used below is a subtree
of the prefix tree, with the unused indices isolated. -/

def idx : List ℕ ≃ ℕ := Denumerable.eqv _

def route (l : List ℕ) : List ℕ → List ℕ
  | [] => []
  | i::s => idx (l++[i]) :: route (l++[i]) s

def UniqueAt (N : ℕ → Finset ℕ) (i : ℕ) := ∀ l t, Reduced N i none l → Reduced N i none t →
  l.getLastD i = t.getLastD i → l = t

def Prefix (N : ℕ → Finset ℕ) := ∀ l, ∀ j ∈ N (idx l),
  (∃ i, j = idx (l++[i])) ∨ ∃ t i, l = t++[i] ∧ j = idx t

variable {N : ℕ → Finset ℕ} {d : Option ℕ}

theorem Prefix.outbound (h : Prefix N) (hr : Reduced N (idx l) d s)
    (hd : ∀ t i, l = t++[i] → d = some (idx t)) :
    ∃ p, s = route l p ∧ s.getLastD (idx l) = idx (l++p) := by
  induction s generalizing l d with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons j s ih =>
    rw [Reduced] at hr
    rcases h l j hr.1 with ⟨i,rfl⟩|⟨t,i,hl,rfl⟩
    · obtain ⟨p,hp,he⟩ := ih hr.2.2 (by
        intro u a e
        have eu : l = u := by simpa using congrArg List.dropLast e
        rw [eu])
      exact ⟨i::p,by rw [route,hp],by rw [List.getLastD_cons,he];simp⟩
    exact (hr.2.1 (hd t i hl).symm).elim

theorem Prefix.top (h : Prefix N) : UniqueAt N (idx []) := by
  intro l t hl ht he
  obtain ⟨p,hp,h₁⟩ := h.outbound hl (by simp)
  obtain ⟨q,hq,h₂⟩ := h.outbound ht (by simp)
  have he' : p = q := idx.injective (h₁.symm.trans (he.trans h₂))
  rw [hp,hq,he']

def cross (i j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | a::u => if a = i then u else j::a::u

theorem cross_back (hl : Reduced N j none l) : cross j i (cross i j l) = l := by
  cases l with
  | nil => simp [cross]
  | cons a r =>
    by_cases h : a = i
    · subst a
      cases r with
      | nil => simp [cross]
      | cons b s =>
        have hb : b ≠ j := fun e => hl.2.2.2.1 (congrArg some e)
        simp [cross,hb]
    simp [cross,h]

theorem cross_end (i j : ℕ) (l : List ℕ) :
    (cross i j l).getLastD i = l.getLastD j := by
  cases l <;> simp only [cross,List.getLastD_cons,List.getLastD_nil]
  split <;> simp_all only [List.getLastD_cons]

theorem cross_path (hj : j ∈ N i) (hl : Reduced N j none l) :
    Reduced N i none (cross i j l) := by
  cases l with
  | nil => exact ⟨hj,by simp,trivial⟩
  | cons a r =>
    by_cases h : a = i
    · subst a
      rw [cross,ite_eq_left rfl]
      cases r with
      | nil => trivial
      | cons b s => exact ⟨hl.2.2.1,by simp,hl.2.2.2.2⟩
    rw [cross,ite_eq_right h]
    exact ⟨hj,by simp,hl.1,by simpa using h,hl.2.2⟩

theorem UniqueAt.move (h : UniqueAt N i) (hj : j ∈ N i) : UniqueAt N j := by
  intro l s hl hs he
  have hh := h _ _ (cross_path hj hl) (cross_path hj hs) (by rwa [cross_end,cross_end])
  exact (cross_back hl (i:=i)).symm.trans ((congrArg (cross j i) hh).trans (cross_back hs))

theorem Prefix.forest (h : Prefix N) (hnext : ∀ l i,
    N (idx (l++[i])) ≠ ∅ → idx (l++[i]) ∈ N (idx l)) : Acyclic N := by
  suffices ∀ l, UniqueAt N (idx l) from fun i => idx.surjective.forall.mpr this i
  intro l
  induction l using List.reverseRecOn with
  | nil => exact h.top
  | append_singleton l i ih =>
    by_cases he : N (idx (l++[i])) = ∅
    · intro a b ha hb _
      cases a <;> cases b <;> simp_all only [Reduced,notMem_empty,false_and]
    exact ih.move (hnext l i he)

end
end Bethe.Tree.Numbering
