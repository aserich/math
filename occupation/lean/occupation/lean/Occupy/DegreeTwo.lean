module
public import Occupy.Rep

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

theorem atMostTwo.cover {A B : Type} {S : Finset A} {p : A → B}
    (h : ∀ a ∈ S, ∃ d e, ∀ b ∈ S, p a = p b → b = d ∨ b = e) : atMostTwo p S := by
  intro a ha b hb c hc hab hac ab ac
  obtain ⟨d,e,q⟩ := h a ha
  have := q a ha rfl
  have := q b hb hab
  have := q c hc hac
  grind

theorem atMostTwo.either {A B : Type} {S : Finset A} {p : A → B} {a b c : A}
    (h : atMostTwo p S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : p a = p b) (hac : p a = p c) (ab : a ≠ b) : c = a ∨ c = b :=
  or_iff_not_imp_left.mpr fun hn => (h _ ha _ hb _ hc hab hac ab (Ne.symm hn)).symm

variable [NeZero l]

theorem Rep.Sane.thin (H : X.Sane) : Thin X.edges := by
  constructor
  · apply atMostTwo.cover
    intro a ha
    obtain ⟨i,hi⟩ : ∃ i, a.1.1 = X.v i := by
      obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp ha
      · exact ⟨i,rfl⟩
      · exact ⟨i+1,rfl⟩
    refine ⟨X.out i, X.back (i-1),?_⟩
    intro b hb e
    obtain ⟨j,rfl|rfl⟩ := Rep.mem_edges.mp hb
    · exact Or.inl (congrArg _ (H.iv (e.symm.trans hi)))
    · have h : j+1 = i := H.iv (e.symm.trans hi)
      exact Or.inr (congrArg _ (eq_sub_iff_add_eq.mpr h))
  · apply atMostTwo.cover
    intro a ha
    obtain ⟨i,hi⟩ : ∃ i, a.2.1 = X.u i := by
      obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp ha <;> exact ⟨i,rfl⟩
    refine ⟨X.out i,X.back i,?_⟩
    intro b hb e
    obtain ⟨j,rfl|rfl⟩ := Rep.mem_edges.mp hb
    · exact Or.inl (congrArg _ (H.iu (e.symm.trans hi)))
    · exact Or.inr (congrArg _ (H.iu (e.symm.trans hi)))

theorem Rep.Sane.full (H : X.Sane) (ht : Thin T) (hs : X.edges ⊆ T)
    (ha : a ∈ T) (hb : b ∈ X.edges) (h : a.1.1 = b.1.1 ∨ a.2.1 = b.2.1) :
    a ∈ X.edges := by
  rcases h with h | h
  · obtain ⟨i,hi⟩ : ∃ i, a.1.1 = X.v i := by
      obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp hb
      · exact ⟨i,h⟩
      · exact ⟨i+1,h⟩
    have hg : (X.out i).1.1 = (X.back (i-1)).1.1 := by simp [Rep.out,Rep.back]
    rcases ht.left.either (hs (X.out_mem i)) (hs (X.back_mem (i-1))) ha hg hi.symm
        (H.ne _ _) with rfl|rfl
    · exact X.out_mem _
    · exact X.back_mem _
  · obtain ⟨i,hi⟩ : ∃ i, a.2.1 = X.u i := by
      obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp hb <;> exact ⟨i,h⟩
    rcases ht.right.either (hs (X.out_mem i)) (hs (X.back_mem i)) ha rfl hi.symm
        (H.ne _ _) with rfl|rfl
    · exact X.out_mem _
    · exact X.back_mem _
end
end Occupy
