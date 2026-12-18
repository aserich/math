import Switches
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


theorem member (e : Design n tag) (A : Finset (Pair n k)) :
    e ∈ avoid tag A ↔ ∀ p ∈ A, clean e p := by
  unfold avoid
  exact mem_filter.trans (and_iff_right (mem_univ e))

set_option maxHeartbeats 1500000 in
theorem bad_bound (tag : Fin k → Y) (A : Finset (Pair n k)) (p : Pair n k) :
    ((avoid tag A).card - (avoid tag (insert p A)).card) * (n-k*k) ≤ (avoid tag A).card*k := by
  let G := avoid tag A
  let H := avoid tag (insert p A)
  let bad := G \ H
  let safeSet := fun e : Design n tag => univ \ forbidden e p.1
  let r := fun z : (Σ _ : Design n tag, Fin n) =>
    (toggle z.1 p z.2,(z.1.val (p.1,p.2.1)).2)
  have he (e) (h : e ∈ bad) : ¬ clean e p := by
    have hg := mem_sdiff.mp h
    intro hx
    apply hg.2
    apply (member e _).mpr
    intro q hq
    rcases mem_insert.mp hq with rfl | hh
    · exact hx
    · exact (member e _).mp hg.1 q hh
  have hh : H ⊆ G := by
    intro e he
    exact (member e A).mpr fun q hq => (member e (insert p A)).mp he q (mem_insert_of_mem hq)
  calc
    _ = ∑ _e ∈ bad, (n-k*k) := by
      rw [sum_const,smul_eq_mul,show bad.card = G.card - H.card from card_sdiff_of_subset hh]
    _ ≤ (bad.sigma safeSet).card := by
      rw [card_sigma]
      refine sum_le_sum fun e _ => ?_
      unfold safeSet
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      exact Nat.sub_le_sub_left (forbidden_size e p.1) _
    _ ≤ (G ×ˢ (univ : Finset (Fin k))).card := by
      apply card_le_card_of_injOn r
      · rintro ⟨e,s⟩ hz
        obtain ⟨hb,hs⟩ := mem_sigma.mp hz
        have hg := mem_sdiff.mp hb
        refine mem_product.mpr ⟨(member _ A).mpr ?_,mem_univ _⟩
        intro q hq
        exact keeps_clean e p (mem_sdiff.mp hs).2 ((member e A).mp hg.1 q hq)
      · rintro ⟨e,s⟩ hz ⟨f,t⟩ hz' heq
        obtain ⟨ht,hi⟩ := Prod.mk.inj heq
        change toggle e p s = toggle f p t at ht
        have h1 := recovered e p s (he _ (mem_sigma.mp hz).1)
        have h2 := recovered f p t (he _ (mem_sigma.mp hz').1)
        rw [ht,hi] at h1
        have he' := (toggle f p t).val.injective (h1.trans h2.symm)
        have hs : s=t := congrArg Prod.fst he'
        subst t
        have hh' : e=f := by simpa only [undo] using congrArg (fun x => toggle x p s) ht
        subst f
        rfl
    _ = _ := by simp [G]
end Codes.Simple
