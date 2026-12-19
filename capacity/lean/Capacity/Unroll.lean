module

public import Capacity.Formula

/-! Arithmetic formula size at every directed edge. -/
@[expose] public section
namespace Capacity
noncomputable section

def rowCost : ℕ := 1+2^31*(1+31)

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)

def visibleCost := 1+Fintype.card P.Visible*(2+Fintype.card P.VPort)
def hiddenCost := 1+2*(2+P.D)
def growth := (P.visibleCost+P.hiddenCost)*rowCost

theorem growth_pos : 0 < P.growth := by
  unfold growth visibleCost hiddenCost rowCost
  positivity
end Layout

namespace Net
variable {ι U : Type} (N : Net ι) (src : Set (U → ℕ))
  {n : ℕ} (K : N.Keys) (σ : N.Rows) (p : N.Sheet)

def Computed (n : ℕ) (x : U → N.Mail ℕ) :=
  ∀ l i q a b,Formula src n (fun u ↦ x u l i q a b)

theorem initial_cost : N.Computed src 1 (fun _u ↦ N.startMsg id p) := by
  intro l i q a b
  apply Formula.const
  unfold startMsg
  simp only [id_eq]
  split <;> first | exact le_rfl | split <;> decide

theorem check_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n) :
    N.Computed src (rowCost*n) (fun u ↦ N.checkMsg id K σ (x u)) := by
  intro l i q a b
  let I := {p : Port // p ≠ (q,a.2)}
  let v (u : U) (j : I) := N.readRow (N.toChecks K (x u)) l ⟨i,a.1⟩ j.val
  have he (j : I) (c : B₂) : Formula src n (fun u ↦ v u j c) :=
    hx (N.reverse K i j.val.1 (l,a.1,j.val.2)).1 i j.val.1
      (N.reverse K i j.val.1 (l,a.1,j.val.2)).2 c
  have h := Formula.row (σ l ⟨i,a.1⟩) b v he hn
  have hc : Fintype.card I = 31 := by
    unfold I
    rw [Fintype.card_subtype_compl]
    simp [Port]
  rw [hc] at h
  exact h

theorem send_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) :
    N.Computed src n (fun u ↦ N.toSites K (x u)) :=
  fun l i q a b ↦ hx (N.forward K i q (l,a)).1 i q (N.forward K i q (l,a)).2 b

variable (e : N.Screen)

theorem hidden_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n)
    (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) (j : N.P.Inner) (b : B₂) :
    Formula src (N.P.hiddenCost*n) (fun u ↦ N.hiddenMsg id e (x u) l i m j b) := by
  let I := {k : N.P.Inner // k ≠ j}
  let v := fun u (k : I) ↦ x u l i false ((N.P.split i).symm (m,k.val))
  have hl (c : B₂) : (N.hiddenWeight (R:=ℕ) e l ⟨i,m⟩ c) ≤ 1 := by
    unfold hiddenWeight
    split <;> decide
  have h := Formula.site id (fun _ : I ↦ id) b (fun _ ↦ N.hiddenWeight e l ⟨i,m⟩) v
    (fun c ↦ Formula.const _ (hl c))
    (fun k c ↦ hx l i false ((N.P.split i).symm (m,k.val)) c) hn
  refine h.more (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _))
  rw [show Fintype.card B₂ = 2 from Fintype.card_fin _]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    ((Fintype.card_le_of_injective (fun k : I ↦ k.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin N.P.D)) _)

theorem fullHidden_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n)
    (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) (b : B₂) :
    Formula src (N.P.hiddenCost*n) (fun u ↦ N.fullHidden id e (x u) l i m b) := by
  let I := N.P.Inner
  let v := fun u (k : I) ↦ x u l i false ((N.P.split i).symm (m,k))
  have hl (c : B₂) : (N.hiddenWeight (R:=ℕ) e l ⟨i,m⟩ c) ≤ 1 := by
    unfold hiddenWeight
    split <;> decide
  have h := Formula.site id (fun _ : I ↦ id) b (fun _ ↦ N.hiddenWeight e l ⟨i,m⟩) v
    (fun c ↦ Formula.const _ (hl c))
    (fun k c ↦ hx l i false ((N.P.split i).symm (m,k)) c) hn
  rw [show Fintype.card B₂ = 2 from Fintype.card_fin _,
    show Fintype.card I = N.P.D from Fintype.card_fin _] at h
  exact h

variable [Fintype ι] [DecidableEq ι] (L : U → N.Inputs ℕ)
  (hl : ∀ l a,Formula src 1 fun u ↦ L u l a)
include hl

theorem visible_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n)
    (l : N.Loc) (j : N.P.VPort) (b : B₂) :
    Formula src (N.P.visibleCost*n) (fun u ↦ N.visibleMsg id (L u) (x u) l j b) := by
  let I := {k : N.P.VPort // k ≠ j}
  let v := fun u (k : I) ↦ x u l k.val.1.1 true (k.val.1.2,k.val.2)
  have h := Formula.site (N.P.read j) (fun k : I ↦ N.P.read k) b (fun u ↦ L u l) v
    (hl l) (fun k c ↦ hx l k.val.1.1 true (k.val.1.2,k.val.2) c) hn
  exact h.more (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Fintype.card_le_of_injective (fun k : I ↦ k.val)
      Subtype.val_injective) _)) _))

theorem site_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n) :
    N.Computed src ((N.P.visibleCost+N.P.hiddenCost)*n)
      (fun u ↦ N.siteMsg id e p (L u) (x u)) := by
  intro l i q a b
  by_cases h : N.F.free l.1
  · cases q
    · simp only [siteMsg,h,ite_true,Bool.false_eq_true,ite_false]
      exact (N.hidden_cost src e hx hn l i (N.P.split i a).1 (N.P.split i a).2 b).more
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    simp only [siteMsg,h,ite_true]
    have hs (l : N.Loc) (u : N.P.Visible) :
        Formula src 1 (fun z ↦ N.screen e (L z) l u) := by
      by_cases he : e.visible l u
      · simp only [screen,he,ite_true]
        exact hl l u
      simp only [screen,he]
      exact Formula.const 0 (by decide)
    exact (N.visible_cost src (fun z ↦ N.screen e (L z)) hs hx hn l (N.P.socket i a) b).more
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  simp only [siteMsg,h,ite_false]
  exact (N.initial_cost src p l i q a b).more (Nat.mul_pos
    (by unfold Layout.visibleCost;omega) hn)

theorem unroll (t : ℕ) :
    N.Computed src (N.P.growth^t) (fun u ↦ N.decode id e K σ p (L u) t) := by
  induction t with
  | zero => rw [pow_zero];exact N.initial_cost src p
  | succ t ih =>
    rw [pow_succ',Layout.growth,mul_assoc]
    have hn := pow_pos N.P.growth_pos t
    exact N.site_cost src p e L hl (N.send_cost src K (N.check_cost src K σ ih hn))
      (Nat.mul_pos (by decide : 0 < rowCost) hn)

theorem fullVisible_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n)
    (l : N.Loc) (j : N.P.VPort) (b : B₂) :
    Formula src (N.P.visibleCost*n) (fun u ↦ N.fullVisible id (L u) (x u) l j b) := by
  let I := N.P.VPort
  let v := fun u (k : I) ↦ x u l k.1.1 true (k.1.2,k.2)
  have h := Formula.site (N.P.read j) (fun k : I ↦ N.P.read k) b (fun u ↦ L u l) v
    (hl l) (fun k c ↦ hx l k.1.1 true (k.1.2,k.2) c) hn
  exact h

theorem final_cost {x : U → N.Mail ℕ} (hx : N.Computed src n x) (hn : 0 < n) :
    N.Computed src ((N.P.visibleCost+N.P.hiddenCost)*n)
      (fun u ↦ N.finalSite id e p (L u) (x u)) := by
  intro l i q a b
  by_cases h : N.F.free l.1
  · cases q
    · simp only [finalSite,h,ite_true,Bool.false_eq_true,ite_false]
      exact (N.fullHidden_cost src e hx hn l i (N.P.split i a).1 b).more
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    simp only [finalSite,h,ite_true]
    have hs (l : N.Loc) (u : N.P.Visible) :
        Formula src 1 (fun z ↦ N.screen e (L z) l u) := by
      by_cases he : e.visible l u
      · simp only [screen,he,ite_true]
        exact hl l u
      simp only [screen,he]
      exact Formula.const 0 (by decide)
    exact (N.fullVisible_cost src (fun z ↦ N.screen e (L z)) hs hx hn l (N.P.socket i a) b).more
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  simp only [finalSite,h,ite_false]
  exact (N.initial_cost src p l i q a b).more (Nat.mul_pos
    (by unfold Layout.visibleCost;omega) hn)

theorem posterior_cost (t : ℕ) :
    N.Computed src (N.P.growth^t) (fun u ↦ N.posterior id e K σ p (L u) t) := by
  cases t with
  | zero => rw [pow_zero];exact N.initial_cost src p
  | succ t =>
    have ih := N.unroll src K σ p e L hl t
    rw [pow_succ',Layout.growth,mul_assoc]
    have hn := pow_pos N.P.growth_pos t
    exact N.final_cost src p e L hl (N.send_cost src K (N.check_cost src K σ ih hn))
      (Nat.mul_pos (by decide : 0 < rowCost) hn)

end Net
end
end Capacity


