module
public import Sockets.Chart

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

/-- Add one live row at position 0. -/
def grown (I : Finset (Fin n)) := insert (0 : Fin (n+1)) (I.image Fin.succ)

@[simp] theorem grown_zero (I : Finset (Fin n)) : (0 : Fin (n+1)) ∈ grown I :=
  mem_insert_self _ _

@[simp] theorem grown_succ (I : Finset (Fin n)) (r : Fin n) :
    r.succ ∈ grown I ↔ r ∈ I := by simp [grown]

@[simp] theorem grown_card (I : Finset (Fin n)) : (grown I).card = I.card+1 := by
  rw [grown,card_insert_of_notMem (by simp),card_image_of_injective _ (Fin.succ_injective _)]

@[simp] theorem grown_idle (I : Finset (Fin n)) : (grown I)ᶜ.card = Iᶜ.card := by
  rw [card_compl,card_compl,grown_card,Fintype.card_fin,Fintype.card_fin]
  omega

/-- Choose one empty row for the new factor and one distinct active row
    for each possible hit. These choices do not depend on the matching. -/
structure Buffers (I : Finset (Fin n)) (k : ℕ) where
  z : Fin n
  g : Fin k → Fin n
  idle : z ∉ I
  active : ∀ i, g i ∈ I
  inj : Function.Injective g

theorem buffers_exist (ha : k ≤ I.card) (hz : 0 < Iᶜ.card) : Nonempty (Buffers I k) := by
  obtain ⟨z,hz⟩ := card_pos.mp hz
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card I by simpa using ha)
  exact ⟨⟨z,fun i => (g i).val,mem_compl.mp hz,fun i => (g i).property,
    fun _ _ he => g.injective (Subtype.ext he)⟩⟩

namespace Buffers

variable (Bf : Buffers I k)

def base (Bf : Buffers I k) := I \ (univ.image Bf.g)
def order (Bf : Buffers I k) : Fin (k+1) → Fin n := Fin.cons Bf.z Bf.g
def slots (Bf : Buffers I k) := sources (k := k) Bf.order

theorem diff (j : Fin k) : Bf.g j ≠ Bf.z := fun h => Bf.idle (h ▸ Bf.active j)

@[simp] theorem order_zero : Bf.order 0 = Bf.z := Fin.cons_zero ..
@[simp] theorem order_succ (j : Fin k) : Bf.order j.succ = Bf.g j := Fin.cons_succ ..

theorem order_inj : Function.Injective Bf.order := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Bf.inj.eq_iff,Bf.diff,fun j => (Bf.diff j).symm]

theorem slots_inj : Function.Injective Bf.slots := sources_inj Bf.order_inj

theorem g_off (i : Fin k) : Bf.g i ∉ Bf.base := by simp [base]
theorem z_off : Bf.z ∉ Bf.base := fun h => Bf.idle (mem_sdiff.mp h).1

theorem base_at (r : Fin n) (hr : ∀ i, r ≠ Bf.g i) : r ∈ Bf.base ↔ r ∈ I := by
  simp [base,fun i => (hr i).symm]

theorem idle_subset : Iᶜ ⊆ Bf.baseᶜ := fun _ h => mem_compl.mpr
  fun hr => mem_compl.mp h (mem_sdiff.mp hr).1

theorem base_free (Q : Type) : (free (cold Q k Bf.base)).Nonempty :=
  ⟨Bf.z,by rw [free_cold];exact mem_compl.mpr Bf.z_off⟩

include Bf in
theorem new_free (Q : Type) : (free (cold Q k (grown I))).Nonempty :=
  ⟨Bf.z.succ,by rw [free_cold,mem_compl,grown_succ];exact Bf.idle⟩

theorem unused (Q : Type) (x : Ports k) : (Bf.slots x).1 ∈ free (cold Q k Bf.base) := by
  rw [free_cold,mem_compl]
  change Bf.order x.1 ∉ _
  cases x.1 using Fin.cases <;> simp [Bf.g_off,Bf.z_off]

theorem install [Fintype S] (M : Model S Q k) :
    Install M (cold Q k Bf.base) (cold Q k I) Bf.g (fun _ => M.factor) := by
  refine ⟨Bf.inj,fun i => ?_,fun i => ?_,fun r hr => ?_⟩
  · rw [free_cold,mem_compl];exact Bf.g_off i
  · rw [cold,ite_eq_left (Bf.active i)];rfl
  simp only [cold,Bf.base_at r hr]

end Buffers

end
end Sockets

