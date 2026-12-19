module
public import ModuleSAT.JoinTrees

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
  {Z : Finset (Fin n)} {w : Fin k → Fin n} {B' : Fin k → Instance G F k n m}

omit [NeZero N] in
/-- Build an actual instance. The two pools can be arbitrary finite sets
    of row and variable names with the right sizes. -/
theorem TreeDP.realize (h : TreeDP p q k N d y l j)
    (hs : S.card = l) (hv : Z.card = treeSize k l) :
    ∃ B : Instance G F k n m, ∃ t ∈ Z, lawful p q B S ∧ verts B S ⊆ Z ∧ forest B S ∧
      ∀ x, solves x B S → d (x t) = y := by
  induction h generalizing S Z with
  | start =>
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < Z.card from by rw [hv,treeSize];omega)
    rw [card_eq_zero.mp hs]
    refine ⟨fun _ => ((0,fun _ => t),0),t,ht,fun _ h => (notMem_empty _ h).elim,
      by simp,?_,fun _ _ => rfl⟩
    exact fun _ h h' => (h'.ne_empty (subset_empty.mp h)).elim
  | @link D W M h a b ha hb χ i hu he ih =>
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨P,hp,hc⟩ := pools_exist (S.erase r) M (by rw [card_erase_of_mem hr,hs];omega)
    have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
    obtain ⟨V,hV,hv'⟩ := pools_exist Z (fun j => treeSize k (M j)) (hv.trans (tree_sum hk M))
    choose B' w hw hl hm hf hx using fun j => ih j (hc j) (hv' j)
    obtain ⟨B,hB,hB'⟩ := hp.splice B' ((a,w),b)
    have hh := hB' r (notMem_erase _ _)
    have ht (s) (hst : s ∈ S) (h' : s ≠ r) : ∃ j, s ∈ P j :=
      (hp.mem s).mp (mem_erase.mpr ⟨h',hst⟩)
    have hverts (j) (T) (ht : T ⊆ P j) : verts B T = verts (B' j) T :=
      verts_eq fun e he => by rw [slots,slots,hB _ _ (ht he)]
    have hvv (j) : verts B (P j) ⊆ V j := by
      rw [hverts j _ (Subset.refl _)]
      exact hm j
    have hroot (j) : slots B r j ∈ V j := by rw [slots,hh];exact hw j
    refine ⟨B,w i,hV.sub i (hw i),?_,?_,join_forest hk hp hV hroot hvv ?_,?_⟩
    · intro s hs
      by_cases h : s = r
      · rw [h,hh]
        exact ⟨ha,hb⟩
      obtain ⟨j,hj⟩ := ht _ hs h
      rw [hB j _ hj]
      exact hl j s hj
    · intro t h
      obtain ⟨s,hs,c,rfl⟩ := mem_verts.mp h
      by_cases h : s = r
      · rw [h]
        exact hV.sub c (hroot c)
      obtain ⟨j,hj⟩ := ht _ hs h
      exact hV.sub j (hvv _ (slot_end B hj _))
    · intro j T ht hn
      rw [hverts j T ht]
      exact hf j T ht hn
    intro x h
    apply join_forces he _ (hh ▸ h r hr)
    intro j
    apply hx j x
    intro s hs
    rw [← hB j s hs]
    exact h _ (mem_erase.mp (hp.sub j hs)).2


def pattern (B : Instance G F k n m) (S : Finset (Fin m)) :=
  minimal B S ∧ (verts B S).card = treeSize k S.card

theorem First.witness (h : First p q k l) (hk : 2 ≤ k) :
    ∃ B : Instance G F k (treeSize k l) l, lawful p q B univ ∧ forest B univ ∧
      pattern B univ := by
  obtain ⟨y,hy,hd⟩ := h.1
  obtain ⟨B,r,_,hl,_,hf,hh⟩ := hd.realize
    (show #(univ : Finset (Fin l)) = l by simp)
    (show #(univ : Finset (Fin (treeSize k l))) = treeSize k l by simp)
  have hm : ModuleSAT.minimal B univ := by
    refine ⟨?_,fun T ht => h.solves hk (hf.sub ht.1) (fun _ he => hl _ (ht.1 he)) ?_⟩
    · rintro ⟨x,hx⟩
      exact hy (hh x hx).symm
    simpa using card_lt_card ht
  exact ⟨B,hl,hf,hm,hm.eq_size hf⟩

theorem First.optimum (h : First p q k l) (hk : 2 ≤ k) :
    IsLeast {j | ∃ B : Instance G F k (treeSize k j) j,
      lawful p q B univ ∧ forest B univ ∧ ¬sat B} l := by
  obtain ⟨B,hl,hf,hm,_⟩ := h.witness hk
  refine ⟨⟨B,hl,hf,fun he => hm.1 ((solvable_univ B).mpr he)⟩,?_⟩
  rintro j ⟨C,hc,hg,hn⟩
  exact le_of_not_gt fun hj => hn ((solvable_univ C).mp
    (h.solves hk hg hc (by simpa using hj)))

end
end ModuleSAT

