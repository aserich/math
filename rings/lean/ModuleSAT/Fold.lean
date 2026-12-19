module
public import ModuleSAT.Gather
public import ModuleSAT.Connected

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
  {ξ : Fin m → F →+ ZMod N} {U : Fin n → G →+ ZMod N}
  {W' : Fin n → ZMod N} {M' : Fin n → ℕ} {v : Fin k → Fin n}

omit [NeZero N] in
theorem extract_tree (hk : 2 ≤ k) (hf : forest B S) (hl : lawful p q B S)
    (hs : balanced B S ξ U) (he : (∑ i, W' i) + ∑ r ∈ S, ξ r (B r).2 ≠ 0)
    (h : ∀ t, produces p q k N (U t) (W' t) (M' t)) :
    ∃ j ≤ (∑ i, M' i) + S.card, contradictionAt p q k N j := by
  induction S using Finset.strongInductionOn generalizing U W' M' with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨r,hr,i,ht⟩ := hf.terminal hk hS
      have hi := hf.injective hr
      have hs' : balanced B (S.erase r) ξ (refreshed (slots B r) U (B r).1.1 (ξ r)) := by
        intro x
        rw [refreshed_sum hi,show ((B r).1.1, slots B r) = (B r).1 from rfl,add_assoc,add_comm (ξ r _),sum_erase_add _ _ hr]
        exact hs x
      have he' : (∑ t, gather (slots B r) i W' (ξ r (B r).2) t) +
          ∑ f ∈ S.erase r, ξ f (B f).2 ≠ 0 := by
        rw [gather_sum hi,add_assoc,add_comm (ξ r _),sum_erase_add _ _ hr]
        exact he
      obtain ⟨j,hj,hc⟩ := ih _ (erase_ssubset hr) (hf.sub (erase_subset _ _))
        (fun f hu => hl _ (mem_erase.mp hu).2) hs' he' (gather_step hr hi ht hl hs h)
      rw [gather_sum hi,card_erase_of_mem hr] at hj
      have := card_pos.mpr hS
      exact ⟨j,by omega,hc⟩
    rw [not_nonempty_iff_eq_empty.mp hS] at hs he
    simp only [sum_empty,add_zero] at he
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero he
    have hu : U t = 0 := by
      ext x
      have hx := hs (Pi.single t x)
      rw [sum_empty,add_zero,Fintype.sum_eq_single t,Pi.single_eq_same] at hx
      · exact hx
      exact fun j hj => by rw [Pi.single_eq_of_ne hj,map_zero]
    have hh := h t
    rw [hu] at hh
    exact ⟨M' t,le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ t))
      (Nat.le_add_right ..),_,ht,hh⟩

theorem forest.obstruction (hf : forest B S) (hk : 2 ≤ k)
    (hl : lawful p q B S) (hn : ¬solvable B S) :
    ∃ j ≤ S.card, contradictionAt p q k (modulus G F) j := by
  obtain ⟨ξ,ha,hb⟩ := certificate (output_period G) hn
  have hh : balanced B S ξ 0 := fun x => by simpa using ha x
  have he : (∑ _ : Fin n, (0 : ZMod (modulus G F))) + ∑ r ∈ S, ξ r (B r).2 ≠ 0 := by
    simpa using hb
  simpa using extract_tree hk hf hl hh he (M' := 0) (fun _ => empty_tree _ _ _ _)

theorem First.solves (hh : First p q k l) (hk : 2 ≤ k)
    (hf : forest B S) (hl : lawful p q B S) (hc : S.card < l) : solvable B S := by
  by_contra hn
  obtain ⟨j,hj,he⟩ := hf.obstruction hk hl hn
  exact hc.not_ge ((hh.minimal he).trans hj)

end
end ModuleSAT

