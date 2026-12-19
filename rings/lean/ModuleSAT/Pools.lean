module
public import ModuleSAT.Fold

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {P : Fin k → Finset (Fin m)} {V : Fin k → Finset (Fin n)}

structure Pools (S : Finset (Fin m)) (P : Fin k → Finset (Fin m)) : Prop where
  cover : univ.biUnion P = S
  disj : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint P

theorem pools_exist (S : Finset (Fin m)) (M : Fin k → ℕ) (h : S.card = ∑ i, M i) :
    ∃ P, Pools S P ∧ ∀ i, (P i).card = M i := by
  let e : (Σ i, Fin (M i)) ≃ S := Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  let f (i) (t : Fin (M i)) := (e ⟨i,t⟩).val
  have he {i j} {s : Fin (M i)} {t : Fin (M j)} (hh : f i s = f j t) :
      (⟨i,s⟩ : Σ r, Fin (M r)) = ⟨j,t⟩ := e.injective (Subtype.ext hh)
  refine ⟨fun i => univ.image (f i),⟨?_,?_⟩,?_⟩
  · ext t
    simp only [mem_biUnion,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨i,j,rfl⟩
      exact (e ⟨i,j⟩).property
    intro ht
    obtain ⟨⟨i,j⟩,hh⟩ := e.surjective ⟨t,ht⟩
    exact ⟨i,j,congrArg Subtype.val hh⟩
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,h⟩ := mem_image.mp ht'
    exact hij (Sigma.mk.inj_iff.mp (he h.symm)).1
  intro i
  have hi : Function.Injective (f i) := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (he h)).2
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem Pools.mem (h : Pools S P) (r) : r ∈ S ↔ ∃ j, r ∈ P j := by
  rw [← h.cover]
  simp

theorem Pools.sub (h : Pools S P) (i) : P i ⊆ S := fun _ ht => (h.mem _).mpr ⟨i,ht⟩

theorem Pools.count (h : Pools S P) (T : Finset (Fin m)) :
    (T ∩ S).card = ∑ j, (T ∩ P j).card := by
  rw [← h.cover,inter_biUnion]
  exact card_biUnion (h.disj.mono (fun _ => inter_subset_right))

theorem Pools.splice {X : Type} (h : Pools S P) (f : Fin k → Fin m → X) (x : X) :
    ∃ g : Fin m → X, (∀ j, ∀ r ∈ P j, g r = f j r) ∧ (∀ r ∉ S, g r = x) := by
  classical
  refine ⟨fun r => if hr : ∃ j, r ∈ P j then f hr.choose r else x,?_,?_⟩
  · intro j r hr
    have hh := (h.mem r).mp (h.sub j hr)
    simp only [dite_eq_left hh]
    rw [h.disj.elim (mem_univ hh.choose) (mem_univ j)
      (fun he => disjoint_left.mp he hh.choose_spec hr)]
  intro r hr
  exact dite_eq_right (mt (h.mem r).mpr hr)

theorem tree_sum (hk : 1 ≤ k) (M : Fin k → ℕ) :
    treeSize k ((∑ i, M i)+1) = ∑ i, treeSize k (M i) := by
  simp only [treeSize,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_succ]
  omega

end
end ModuleSAT

