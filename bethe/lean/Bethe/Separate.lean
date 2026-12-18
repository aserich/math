module
public import Bethe.Message

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


variable {s : G.V → Prop} {p q : Finset G.E → ℝ}

/-- No possible open edge crosses this cut. -/
def Cut (F : Finset G.E) (s : G.V → Prop) : Prop :=
  ∀ e ∈ F, s (G.left e) ↔ s (G.right e)

def Side (s : G.V → Prop) (p : Finset G.E → ℝ) : Prop :=
  ∀ A B, (∀ i, s i → G.comp A i = G.comp B i) → p A = p B

theorem clr_side (h : s i) : Side (G:=G) s (M.clr i) := by
  intro A B hx
  rw [clr,clr,color,color,hx i h]

theorem factor_side (hl : s (G.left e)) (hr : s (G.right e)) :
    Side (G:=G) s (M.factor e) := by
  intro A B hx
  simp only [factor,ratio,← comp_eq_iff,color,hx _ hl,hx _ hr]

theorem side_pin (h : Cut (G:=G) (F ∪ H) s) (hp : Side (G:=G) s p)
    (hl : ¬s (G.left e)) (hr : ¬s (G.right e))
    (hi : ∀ t, Side (G:=G) (fun i => ¬s i) t →
      (M.law F H).E (fun A => p A*t A) = (M.law F H).E p * (M.law F H).E t) :
    (M.law F (insert e H)).E p = (M.law F H).E p := by
  apply mul_left_cancel₀ ((M.fac_mean e F H).pos M.hc).ne'
  rw [pin_change,mul_comm ((M.law _ _).E _),← hi _ (M.factor_side hl hr)]
  apply M.law_eq
  intro A ha
  rw [mul_comm]
  congr 1
  refine hp _ _ fun i hsi => comp_insert_of_outside ?_
  have hh : Cut (G:=G) (A ∪ H) s := fun f hf => h f (union_subset_union ha (Subset.refl H) hf)
  rw [mem_union,mem_comp,mem_comp]
  exact fun ht => ht.elim (fun a => hl ((a.closed hh).mpr hsi)) (fun b => hr ((b.closed hh).mpr hsi))

theorem independent (h : Cut (G:=G) (F ∪ H) s) (hp : Side (G:=G) s p)
    (hq : Side (G:=G) (fun i => ¬s i) q) :
    (M.law F H).E (fun A => p A*q A) = (M.law F H).E p * (M.law F H).E q := by
  induction F using Finset.induction_on generalizing H p q with
  | empty => simp only [law_empty]
  | insert e F he ih =>
    have hh : Cut (G:=G) (F ∪ H) s :=
      fun f hf => h f (union_subset_union (subset_insert e F) (Subset.refl _) hf)
    have hi : Cut (G:=G) (F ∪ insert e H) s := by rw [union_insert,← insert_union];exact h
    have heq := h e (mem_union_left _ (mem_insert_self ..))
    rw [split_E _ _ he,split_E _ _ he,split_E _ _ he,ih hh hp hq,ih hi hp hq]
    by_cases hl : s (G.left e)
    · have hd : Cut (G:=G) (F ∪ H) (fun i => ¬s i) := fun f hf => not_congr (hh f hf)
      have ht := M.side_pin hd hq (e:=e) (not_not.mpr hl) (not_not.mpr (heq.mp hl))
        (fun t ht => by
          have hh' : Side (G:=G) s t := by simpa using ht
          simp only [mul_comm (q _),ih hh hh' hq,mul_comm ((M.law F H).E q)])
      rw [ht];ring
    rw [M.side_pin hh hp hl (mt heq.mpr hl) (fun t ht => ih hh hp ht)]
    ring

theorem cut_conn (F : Finset G.E) (i : G.V) : Cut (G:=G) F (G.conn F i) :=
  fun _ he => ⟨fun a => a.trans (conn.edge he),fun a => a.trans (conn.edge he).symm⟩

theorem clr_independent {j : G.V} (h : ¬G.conn F i j) :
    (M.law F ∅).E (fun A => M.clr i A*M.clr j A) =
    M.plusMean i F ∅ * M.plusMean j F ∅ :=
  M.independent (s:=G.conn F i) (by rw [union_empty];exact cut_conn _ _)
    (M.clr_side (.refl _)) (M.clr_side h)

theorem outside_mean (he : e ∉ F) (hl : ¬ G.conn F i (G.left e)) (hr : ¬ G.conn F i (G.right e)) :
    M.plusMean i (insert e F) ∅ = M.plusMean i F ∅ := by
  have hh : Cut (G:=G) (F ∪ ∅) (G.conn F i) := by rw [union_empty];exact cut_conn _ _
  have hp := M.clr_side (s:=G.conn F i) (conn.refl i)
  unfold plusMean
  rw [split_E _ _ he,M.side_pin hh hp hl hr (fun t ht => M.independent hh hp ht)]
  ring

end
end Bethe.Model
