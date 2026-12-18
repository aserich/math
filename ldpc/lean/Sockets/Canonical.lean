module
public import Sockets.Buffers

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

structure Canonical (Bf : Buffers I k) (ρ : Pattern k) (v : Design (n+1) tag) : Prop where
  head : ∀ i, v.val (0,i) = (Bf.z.succ,i)
  hit : ∀ j i, ρ j = some i → v.val ((Bf.g j).succ,i) = (0,j)
  miss : ∀ j, ρ j = none → v.val (Bf.z.succ,j) = (0,j)
  same : ∀ r, r ≠ Bf.z → ∀ i, (∀ j, r = Bf.g j → ρ j ≠ some i) →
    v.val (r.succ,i) = (r.succ,i)

/-- Only a partial specification is needed. The remaining sockets on the
    empty buffer row can be assigned arbitrarily within each tag. -/
theorem Buffers.canonical (Bf : Buffers I k) (hr : Routed tag ρ) :
    ∃ v : Design (n+1) tag, Canonical Bf ρ v := by
  let J := {x : Fin k × Fin k // ρ x.1 = some x.2}
  let s (x : J) := (Bf.g x.val.1,x.val.2)
  let w (x : J) := (Bf.z,x.val.1)
  have hs : Function.Injective s := fun x y h =>
    Subtype.ext (Prod.ext (Bf.inj (congrArg Prod.fst h)) (by have he := congrArg Prod.snd h;exact he))
  have hw : Function.Injective w := by
    intro x y he
    have hu : x.val.1 = y.val.1 := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext hu (Option.some.inj
      (x.property.symm.trans ((congrArg ρ hu).trans y.property))))
  let P (x : Wire n k) := (∃ h, s h = x) ∨ ∃ h, w h = x
  obtain ⟨g,hg,hg',_⟩ := placement (t := kind n tag) (P := P) hs hw
    (fun h => hr _ _ h.property) (fun h => Or.inl ⟨h,rfl⟩) (fun h => Or.inr ⟨h,rfl⟩)
  let v := rowMap tag (Equiv.swap 0 Bf.z.succ) * embedDesign g
  have he (r : Fin n) (i : Fin k) :
      v.val (r.succ,i) =
      (Equiv.swap 0 Bf.z.succ (g.val (r,i)).1.succ,(g.val (r,i)).2) := rfl
  refine ⟨v,?_,?_,?_,?_⟩
  · intro i
    unfold v
    rw [deck_mul,embedDesign_zero,rowMap_apply,Equiv.swap_apply_left]
  · intro j i hi
    have hv : g.val (Bf.g j,i) = (Bf.z,j) := hg ⟨(j,i),hi⟩
    rw [he,hv,Equiv.swap_apply_right]
  · intro j hj
    have hf : ¬P (Bf.z,j) := by
      rintro (⟨h,hh⟩|⟨h,hh⟩)
      · exact Bf.diff _ (congrArg Prod.fst hh)
      have ht : h.val.1 = j := congrArg Prod.snd hh
      have hp := h.property
      rw [ht,hj] at hp
      contradiction
    rw [he,hg' _ hf,Equiv.swap_apply_right]
  intro r hr i hi
  have hf : ¬P (r,i) := by
    rintro (⟨h,hh⟩|⟨h,hh⟩)
    · have ht : h.val.2 = i := congrArg Prod.snd hh
      exact hi h.val.1 (congrArg Prod.fst hh.symm) (ht ▸ h.property)
    exact hr (congrArg Prod.fst hh.symm)
  rw [he,hg' _ hf,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    (fun h => hr (Fin.succ_injective _ h))]

namespace Canonical

theorem origin (h : Canonical Bf ρ v) (j : Fin k) :
    origins v j = (ρ j).elim (Bf.z.succ,j) (fun i => ((Bf.g j).succ,i)) := by
  cases hj : ρ j with
  | none => exact (origins_at v j).mpr (h.miss _ hj)
  | some i => exact (origins_at v j).mpr (h.hit _ _ hj)

theorem stamp_eq (h : Canonical Bf ρ v) : stamp (grown I) ∘ origins v = ρ := by
  funext j
  rw [Function.comp_apply,h.origin]
  cases ρ j <;> simp [stamp,Bf.idle,Bf.active]

theorem live (h : Canonical Bf ρ v) (j : Fin k) (hj : (origins v j).1 ∈ grown I) :
    (origins v j).1 = (Bf.g j).succ := by
  rw [h.origin] at hj ⊢
  cases he : ρ j with
  | none => rw [he] at hj; simp [Bf.idle] at hj
  | some => rfl

theorem distinct (h : Canonical Bf ρ v) : separated (grown I) (origins v) := by
  intro i j hi hj he
  rw [h.live _ hi,h.live _ hj] at he
  exact Bf.inj (Fin.succ_injective _ he)

def expand (v : Design (n+1) tag) (e : Design n tag) := embedDesign e * v

theorem vacant_fee (h : Canonical Bf ρ v) (Q : Type) (e : Design n tag) (j : Fin k) :
    idleAt (cold Q k (grown I)) (expand v e) (0,j) = idleFee (ρ j) := by
  have he : (expand v e)⁻¹.val (0,j) = origins v j := by
    have hv : (embedDesign e)⁻¹.val (0,j) = (0,j) := deck_inv (embedDesign e) (0,j)
    rw [expand,mul_inv_rev,deck_mul,hv];rfl
  rw [idleAt,he,h.origin,free_cold]
  cases ρ j <;> simp [idleFee,Bf.active,Bf.idle]

end Canonical

end
end Sockets

