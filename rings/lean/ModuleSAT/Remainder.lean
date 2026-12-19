module
public import ModuleSAT.Void

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

def crowded (j v : ℕ) (B : Instance G F k n m) :=
  ∃ S : Finset (Fin m), S.card = j ∧ (verts B S).card ≤ v

def extraneous (l : ℕ) (B : Instance G F k n m) :=
  (∃ j ∈ range l, crowded (j+1) ((k-1)*(j+1)) B) ∨ crowded (l+1) (treeSize k (l+1)) B

omit [Fintype F] [Fintype G] in
theorem sat_absent (h : sat B) (J : Finset (Finset (Fin m))) : absent J B := by
  obtain ⟨x,hx⟩ := h
  exact fun T _ he => he.1.1 ⟨x,fun i _ => hx i⟩

theorem First.exception (h : First p q k l) (hk : 2 ≤ k) (hl : lawful p q B univ)
    (ha : absent (family m l) B) (hs : ¬sat B) : extraneous l B := by
  obtain ⟨S,_,hm⟩ := minimal_subsystem (B := B) (S := univ) (mt (solvable_univ B).mp hs)
  by_cases hh : l+1 ≤ S.card
  · obtain ⟨T,_,ht,hv⟩ := hm.extract hh
    exact Or.inr ⟨T,ht,hv⟩
  by_cases hf : forest B S
  · have hc : S.card = l := by
      exact le_antisymm (by omega) (le_of_not_gt fun hu => hm.1
        (h.solves hk hf (fun _ _ => hl _ (mem_univ _)) hu))
    exact (ha _ (family_mem.mpr hc) ⟨hm,hm.eq_size hf⟩).elim
  unfold forest at hf
  push Not at hf
  obtain ⟨T,hT,hn,ht⟩ := hf
  have he := card_le_card hT
  have hp := card_pos.mpr hn
  have hc : T.card = T.card-1+1 := by omega
  unfold treeSize at ht
  exact Or.inl ⟨T.card-1,mem_range.mpr (by omega),T,hc,by rw [← hc];omega⟩

variable [NeZero n]

theorem success_le_void (w : Marks G F k) (q : Dist F) (m l : ℕ) :
    success w q n m ≤ voidProb w q n (family m l) :=
  chance_mono _ fun _ he => sat_absent he _

theorem First.error (h : First p q k l) (hk : 2 ≤ k) (m : ℕ) :
    |success (iid p k) q n m - voidProb (iid p k) q n (family m l)| ≤
      chance (systemLaw (iid p k) q n m) (extraneous l) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (success_le_void _ _ _ _)),neg_sub,sub_le_iff_le_add',
    add_comm]
  let P := systemLaw (iid p k) q n m
  have hh : voidProb (iid p k) q n (family m l) ≤
      chance P (fun B => extraneous l B ∨ sat B) := by
    refine chance_delta _ fun B hb ha => or_iff_not_imp_right.mpr ?_
    exact h.exception hk (lawful_iff.mp hb) ha
  exact hh.trans (chance_pair _ _ _)

end
end ModuleSAT

