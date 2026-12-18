module
public import Bethe.GWClock

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {p q t s : ℝ} {N i j : ℕ} {u v : B.V}

abbrev cut (N : ℕ) (p : ℝ) := B.clock.stage N p
abbrev area (c : ℝ) (N : ℕ) (p : ℝ) := (B.cut N p).net c W

theorem keep_eq {v : B.V} (N i : ℕ) : B.tree.keep N v i ↔
    v.1.1 ≤ N ∧ (B.site (v.2 i).2).1 ≤ N := by
  rw [keep,B.degree,B.degree];rfl

theorem cut_eq (N : ℕ) (p : ℝ) (v : B.V) (i : ℕ) :
    (B.cut N p).drop v i ↔ (v.1.1 ≤ N ∧ (B.site (v.2 i).2).1 ≤ N) ∧ (v.2 i).1.2 < p :=
  and_congr_left' (B.keep_eq N i)

theorem cut_link (N : ℕ) (p : ℝ) (h : B.H) (e : Bond W) (g : B.H) :
    (B.cut N p).drop (B.attach h e g) (B.port h) ↔
      ((B.site h).1 ≤ N ∧ (B.site g).1 ≤ N) ∧ e.2 < p := by
  rw [B.cut_eq,B.at_port];rfl

/-- Two views that agree except for a single arm. The gate at that
arm has the same status in both views. -/
structure Agree (N : ℕ) (p : ℝ) (i : ℕ) (v u : B.V) : Prop where
  home : v.1 = u.1
  side : ∀ j, j ≠ i → v.2 j = u.2 j
  gate : (B.cut N p).drop v i ↔ (B.cut N p).drop u i

variable {B}

theorem Agree.drops (h : B.Agree N p i v u) (j : ℕ) :
    (B.cut N p).drop v j ↔ (B.cut N p).drop u j := by
  by_cases e : j = i
  · subst j;exact h.gate
  rw [B.cut_eq,B.cut_eq,h.side j e,h.home]

theorem Agree.ports (h : B.Agree N p i v u) (c : ℝ) :
    (B.area c N p).ports v = (B.area c N p).ports u := by
  ext j
  rw [Omit.mem,Omit.mem,h.drops]
  change j ∈ range v.1.1 ∧ _ ↔ j ∈ range u.1.1 ∧ _
  rw [h.home]

theorem Agree.field (h : B.Agree N p i v u) (c : ℝ) :
    (B.area c N p).b v = (B.area c N p).b u := by
  change v.1.2.val + (∑ j ∈ range v.1.1, (B.cut N p).extra c W v j) =
    u.1.2.val + (∑ j ∈ range u.1.1, (B.cut N p).extra c W u j)
  rw [h.home]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [Omit.extra,Omit.extra,h.drops])

theorem Agree.down (h : B.Agree N p i v u) (hj : j ∈ B.tree.ports v) (hne : j ≠ i) :
    B.Agree N p (B.back v j) (B.move v j) (B.move u j) ∧ B.back v j = B.back u j := by
  have he : B.back v j = B.back u j := congrArg (fun z : B.Arm => B.port z.2) (h.side j hne)
  have hj' : j ∈ B.tree.ports u := by
    change j ∈ range u.1.1
    rw [← h.home]
    exact hj
  refine ⟨⟨?_,?_,?_⟩,he⟩
  · exact congrArg (fun z : B.Arm => B.site z.2) (h.side j hne)
  · intro l hl
    unfold move
    rw [h.side j hne]
    rw [he] at hl
    change l ≠ B.port (u.2 j).2 at hl
    simp [attach,splice,hl]
  rw [show (B.cut N p).drop (B.move v j) (B.back v j) ↔
    (B.cut N p).drop v j from ((B.cut N p).rev v j hj).symm,he,h.drops]
  exact (B.cut N p).rev u j hj'

abbrev dye (B : Branch D) (c : ℝ) (N : ℕ) (p : ℝ) (P : Paint) :=
  Ink.plain (B.area c N p) P

theorem Agree.stem (h : B.Agree N p i v u) (c : ℝ) (P : Paint) (r : ℕ) :
    (B.dye c N p P).stem r v i = (B.dye c N p P).stem r u i := by
  induction r generalizing v u i with
  | zero =>
    change number (P.mark ((B.area c N p).b v),((B.area c N p).ports v).card) =
      number (P.mark ((B.area c N p).b u),((B.area c N p).ports u).card)
    rw [h.field,h.ports]
  | succ r ih =>
    refine Ink.stem_step.mpr ⟨ih h,Equiv.subtypeEquivRight (fun _ => by rw [h.ports]),?_⟩
    intro a
    obtain ⟨hne,hj⟩ := mem_erase.mp a.property
    obtain ⟨hd,hb⟩ := h.down ((Omit.mem _ _ _).mp hj).1 hne
    refine ⟨congrArg (fun z : B.Arm => P.mark (z.1.1.val)) (h.side a.val hne),?_⟩
    exact (ih hd).trans (congrArg ((B.dye c N p P).stem r (B.move u a.val)) hb)

end
end Bethe.GW.Branch
