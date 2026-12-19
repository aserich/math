module
public import Planting.Spacing

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}
variable {e : Ports n d ≃ Ports m k} {i j : Fin n} {u v w : Fin m}

theorem sees_out {X : Rep n d m k 2} (he : assigned X.edges e) (x : ZMod 2) :
    X.u x ∈ row (adj e) (X.v x) :=
  row_mem.mpr ⟨X.x x,congrArg Prod.fst (he _ (X.out_mem x))⟩

theorem sees_back {X : Rep n d m k 2} (he : assigned X.edges e) (x : ZMod 2) :
    X.u x ∈ row (adj e) (X.v (x+1)) :=
  row_mem.mpr ⟨X.y (x+1),congrArg Prod.fst (he _ (X.back_mem x))⟩

theorem twins {X : Rep n 2 m k 2} {e : Ports n 2 ≃ Ports m k} (hs : Simple e)
    (hx : X.Sane) (he : assigned X.edges e) :
    row (adj e) (X.v 0) = row (adj e) (X.v 1) := by
  let T := ({X.u 0, X.u 1} : Finset _)
  have hc : T.card = 2 := by simp [T,hx.iu.ne zero_ne_one]
  have heq (i) (ha : X.u 0 ∈ row (adj e) i) (hb : X.u 1 ∈ row (adj e) i) :
      T = row (adj e) i := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      simp only [T,mem_insert,mem_singleton] at hu
      exact hu.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    · rw [hc]
      exact (hs.degree i).le
  have two : (1:ZMod 2)+1 = 0 := by decide
  exact (heq _ (sees_out he 0) (by simpa only [two] using sees_back he 1)).symm.trans
    (heq _ (by simpa only [zero_add] using sees_back he 0) (sees_out he 1))

theorem twins_iff {e : Ports n 2 ≃ Ports m k} :
    (Simple e ∧ Function.Injective (row (adj e))) ↔ NoCycles 2 e := by
  refine ⟨?_,fun h => ⟨no_two_implies_simple h,no_four le_rfl h⟩⟩
  rintro ⟨hs,hg⟩ T ht he
  obtain ⟨hc,hl⟩ := in_short.mp ht
  by_cases hu : spanLen T ≤ 1
  · exact hs.no T (in_short.mpr ⟨hc,hu⟩) he
  rw [show spanLen T = 2 by omega] at hc
  obtain ⟨X,hx,rfl⟩ := hc.rep
  exact zero_ne_one (hx.iv (hg (twins hs hx he)))

end
end Occupy.Dual
