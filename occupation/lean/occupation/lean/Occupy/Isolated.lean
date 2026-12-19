module
public import Occupy.Clean

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {f : Ports n d → C} {g : Ports m k → C}
variable {e : Ports n d ≃ Ports m k}
open scoped Classical

theorem apart.right : apart T (U ∪ V) ↔ apart T U ∧ apart T V :=
  ⟨fun h => ⟨h.mono (Subset.refl _) subset_union_left,h.mono (Subset.refl _) subset_union_right⟩,
   fun h => (apart_union.mpr ⟨h.1.symm,h.2.symm⟩).symm⟩

theorem Circuit.not_apart (h : Circuit T l) : ¬apart T T := by
  obtain ⟨a,ha⟩ := h.nonempty
  exact fun g => (g a ha a ha).1 rfl

theorem Circuit.only (ht : Circuit T l) (hu : Circuit U h) (hs : T ⊆ U) : T = U :=
  ht.shared hu hu.thin hs (Subset.refl _) fun hd => ht.not_apart (hd.mono (Subset.refl _) hs)

theorem Clean.add (ht : Clean L T e) (hu : Clean L U e) : Clean L (T ∪ U) e := by
  intro V hv hg h
  by_cases ha : apart V T
  · exact (hu V hv hg (fun hb => h (apart.right.mpr ⟨ha,hb⟩))).trans subset_union_right
  exact (ht V hv hg ha).trans subset_union_left

theorem Clean.split (ht : Thin T) (hu : Short L U) (ha : apart T U)
    (h : Clean L (T ∪ U) e) : Clean L T e ∧ Clean L U e := by
  have he := ht.join hu.1.thin ha
  have hh (V) (hv : V ∈ short n d m k L) (hg : assigned V e) (hd : ¬apart V U) : V = U :=
    (in_short.mp hv).1.shared hu.1 he
      (h V hv hg (fun q => hd (apart.right.mp q).2)) subset_union_right hd
  constructor
  · intro V hv hg hd
    have hs := h V hv hg (fun q => hd (apart.right.mp q).1)
    have hd' : apart V U := by
      by_contra hn
      rw [hh V hv hg hn] at hd
      exact hd ha.symm
    intro p hp
    exact (mem_union.mp (hs hp)).resolve_right (disjoint_left.mp hd'.disjoint hp)
  · intro V hv hg hd
    exact (hh V hv hg hd).subset

def isolated (L : ℕ) (e : Ports n d ≃ Ports m k) (T : Pattern n d m k) :=
  (short n d m k L).filter (fun R => assigned R e ∧ Clean L R e ∧ apart T R)

theorem in_isolated :
    U ∈ isolated L e T ↔ Short L U ∧ assigned U e ∧ Clean L U e ∧ apart T U := by
  rw [isolated,mem_filter,in_short]

theorem isolated_apart (hu : U ∈ isolated L e T) (hv : V ∈ isolated L e T) :
    apart U V ↔ V ≠ U := by
  obtain ⟨hu,_,g,_⟩ := in_isolated.mp hu
  obtain ⟨hv,h,_⟩ := in_isolated.mp hv
  constructor
  · rintro a rfl
    exact hu.1.not_apart a
  · intro hne
    by_contra hn
    exact hne (hv.1.only hu.1 (g _ (in_short.mpr hv) h (fun a => hn a.symm)))

theorem isolated_erase (hu : U ∈ isolated L e T) :
    isolated L e (T ∪ U) = (isolated L e T).erase U := by
  ext V
  rw [mem_erase]
  by_cases hv : V ∈ isolated L e T
  · rw [← isolated_apart hu hv, and_iff_left hv,in_isolated,apart_union]
    obtain ⟨h,g,r,a⟩ := in_isolated.mp hv
    exact ⟨fun q => q.2.2.2.2, fun q => ⟨h,g,r,a,q⟩⟩
  refine ⟨fun h => ?_,fun h => (hv h.2).elim⟩
  obtain ⟨a,b,c,q⟩ := in_isolated.mp h
  exact (hv (in_isolated.mpr ⟨a,b,c,(apart_union.mp q).1⟩)).elim
end
end Occupy
