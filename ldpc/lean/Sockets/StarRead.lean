module
public import Sockets.Canonical

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] {M : Model S Q k} {z : Config S (n+1)}

namespace Canonical

theorem direct (h : Canonical Bf ρ v) (e : Design n tag) (hr : r ≠ Bf.z)
    (hi : ∀ j, r = Bf.g j → ρ j ≠ some i) :
    (expand v e).val (r.succ,i) = liftSlot (e.val (r,i)) := by
  rw [expand,deck_mul,h.same r hr i hi]
  rfl

theorem retained (h : Canonical Bf ρ v) (Q : Type) :
    Retained (cold Q k Bf.base) (cold Q k (grown I)) (expand v) (k+1) := by
  constructor
  · rw [free_cold,free_cold,grown_idle]
    exact card_le_card Bf.idle_subset
  refine ⟨Iᶜ.erase Bf.z,?_,?_⟩
  · have hs : free (cold Q k Bf.base) \ Iᶜ.erase Bf.z ⊆ insert Bf.z (univ.image Bf.g) := by
      intro r hr
      rw [free_cold] at hr
      have hh := mem_sdiff.mp hr
      rw [mem_compl,mem_erase,mem_compl] at hh
      by_cases he : r = Bf.z
      · exact mem_insert.mpr (.inl he)
      have hi : r ∈ I := by_contra fun hn => hh.2 ⟨he,hn⟩
      exact mem_insert.mpr (.inr (by_contra fun hn => hh.1 (mem_sdiff.mpr ⟨hi,hn⟩)))
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by
      rw [card_image_of_injective _ Bf.inj,card_univ,Fintype.card_fin]))
  intro r hr
  rw [mem_erase,mem_compl] at hr
  exact ⟨by rw [free_cold,mem_compl,grown_succ];exact hr.2,
    fun e _ => h.direct e hr.1 fun j hj => (hr.2 (hj.symm ▸ Bf.active j)).elim⟩

theorem read_head (h : Canonical Bf ρ v) (M : Model S Q k) (e : Design n tag) :
    readRow M (expand v e) 0 = useRow M ρ 0 ∘ insertMap M (e.val ∘ Bf.slots) := by
  funext z i
  rw [readRow,expand,deck_mul,h.head]
  simp only [Function.comp_apply,useRow,feed,Fin.cons_zero,insertMap,Buffers.slots,sources,
    select,Bf.order_zero]
  rfl

theorem read_body (h : Canonical Bf ρ v) (M : Model S Q k) (e : Design n tag) (j : Fin k) :
    readRow M (expand v e) (Bf.g j).succ =
      useRow M ρ j.succ ∘ insertMap M (e.val ∘ Bf.slots) := by
  funext z i
  simp only [readRow,Function.comp_apply,useRow,feed,Fin.cons_succ,insertMap,Buffers.slots,
    sources,select,Bf.order_succ,patchRow]
  cases he : ρ j with
  | none =>
    rw [h.direct e (Bf.diff j) (fun l hl => by rw [← Bf.inj hl,he];simp)]
    rfl
  | some l =>
    by_cases hi : i=l
    · rw [hi,expand,deck_mul,h.hit _ _ he,embedDesign_zero,Option.elim_some,
        Function.update_self]
      rfl
    have hh (u) (hu : Bf.g j = Bf.g u) : ρ u ≠ some i := by
      rw [← Bf.inj hu,he]
      exact fun hx => hi (Option.some.inj hx).symm
    rw [h.direct e (Bf.diff j) hh,Option.elim_some,Function.update_of_ne hi]
    rfl

theorem elsewhere (h : Canonical Bf ρ v) (M : Model S Q k) (e : Design n tag)
    (r : Fin n) (hr : ∀ i, r ≠ Bf.g i) :
    atRow M (cold Q k (grown I)) (expand v e) r.succ =
      pull (atRow M (cold Q k Bf.base) e r) old := by
  by_cases hz : r=Bf.z
  · simp [atRow,cold,hz,Bf.idle,Bf.z_off,rowChannel]
  have he : readRow M (expand v e) r.succ = readRow M e r ∘ old := by
    funext z i
    rw [readRow,h.direct e hz (fun j hj => (hr j hj).elim)]
    rfl
  simp only [atRow,cold,grown_succ,Bf.base_at r hr,he]
  rfl

end Canonical

end
end Sockets

