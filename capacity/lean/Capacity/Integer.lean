module

public import Capacity.Universal

/-! Division-free BP on a common-denominator table. All messages are
pairs of natural numbers. The final strict comparison preserves ties. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace BP
abbrev Pair := B₂ → ℕ
def lift (m : Pair) : Weight := normalize fun b ↦ (m b:ℝ)
def hard (m : Pair) : B₂ := if m 0 < m 1 then 1 else 0

@[simp] theorem decide_lift (m : Pair) : Ch.decideBit (lift m) = hard m := by
  rw [lift,decide_normalize]
  simp [Ch.decideBit,hard]

variable {I A : Type} [Fintype I] [Fintype A]

theorem row_int [DecidableEq I] (u : B₂) (m : I → Pair) :
    row u (fun i ↦ lift (m i)) = lift (rawRow u m) := by
  unfold lift
  rw [row_norm]
  apply congrArg normalize
  funext b
  simp only [rawRow,Nat.cast_sum,Nat.cast_prod,Nat.cast_ite,Nat.cast_zero]

theorem site_int (t : A → B₂) (s : I → A → B₂) (l : A → ℕ) (m : I → Pair)
    {d : ℝ} (hd : 0 < d) :
    site t s (fun a ↦ d*l a) (fun i ↦ lift (m i)) = lift (rawSite t s l m) := by
  rw [site_factor t s (fun a ↦ (l a:ℝ)) _ hd]
  unfold lift
  rw [site_norm]
  apply congrArg normalize
  funext b
  simp only [rawSite,Nat.cast_sum,Nat.cast_prod,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_mul]
end BP

namespace Net
variable {ι : Type} (N : Net ι)
def lift (x : N.Mail ℕ) : N.Mail ℝ := fun l i q a ↦ BP.lift (x l i q a)
def scale (d : ℝ) (L : N.Inputs ℕ) : N.Inputs ℝ := fun l a ↦ d*L l a

theorem start_int (p : N.Sheet) :
    N.startMsg BP.normalize p = N.lift (N.startMsg id p) := by
  funext l i q a
  simp [lift,startMsg,BP.lift]

theorem check_int (K : N.Keys) (σ : N.Rows) (x : N.Mail ℕ) :
    N.checkMsg BP.normalize K σ (N.lift x) = N.lift (N.checkMsg id K σ x) := by
  funext l i q a
  exact BP.row_int (σ l ⟨i,a.1⟩) (fun j : {p : Port // p ≠ (q,a.2)} ↦
    N.readRow (N.toChecks K x) l ⟨i,a.1⟩ j.val)

variable (e : N.Screen)

theorem hidden_int (y : N.Mail ℕ) (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) (j : N.P.Inner) :
    N.hiddenMsg BP.normalize e (N.lift y) l i m j = BP.lift (N.hiddenMsg id e y l i m j) := by
  have he := BP.site_int id (fun _ : {u : N.P.Inner // u ≠ j} ↦ id) (N.hiddenWeight e l ⟨i,m⟩)
    (fun u ↦ y l i false ((N.P.split i).symm (m,u.val))) one_pos
  simp only [hiddenWeight,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,one_mul] at he
  exact he

theorem fullHidden_int (y : N.Mail ℕ) (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) :
    N.fullHidden BP.normalize e (N.lift y) l i m = BP.lift (N.fullHidden id e y l i m) := by
  have he := BP.site_int id (fun _ : N.P.Inner ↦ id) (N.hiddenWeight e l ⟨i,m⟩)
    (fun u ↦ y l i false ((N.P.split i).symm (m,u))) one_pos
  simp only [hiddenWeight,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,one_mul] at he
  exact he

variable [Fintype ι] [DecidableEq ι] (K : N.Keys) (σ : N.Rows) (p : N.Sheet) (L : N.Inputs ℕ)
  {d : ℝ}

theorem visible_int (hd : 0 < d) (y : N.Mail ℕ) (l : N.Loc) (j : N.P.VPort) :
    N.visibleMsg BP.normalize (N.scale d L) (N.lift y) l j =
    BP.lift (N.visibleMsg id L y l j) :=
  BP.site_int (N.P.read j) (fun u : {u : N.P.VPort // u ≠ j} ↦ N.P.read u) (L l)
    (fun u ↦ y l u.val.1.1 true (u.val.1.2,u.val.2)) hd

theorem site_int (hd : 0 < d) (y : N.Mail ℕ) :
    N.siteMsg BP.normalize e p (N.scale d L) (N.lift y) = N.lift (N.siteMsg id e p L y) := by
  funext l i q a
  by_cases h : N.F.free l.1
  · cases q
    · simp only [siteMsg,h,ite_true,Bool.false_eq_true,ite_false,lift]
      exact N.hidden_int e _ _ _ _ _
    simp only [siteMsg,h,ite_true,lift]
    have he : N.screen e (N.scale d L) = N.scale d (N.screen e L) := by
      funext l u
      simp [screen,scale,mul_ite]
    rw [he]
    exact N.visible_int (N.screen e L) hd _ _ _
  simp only [siteMsg,h,ite_false,start_int,lift]

theorem integer (hd : 0 < d) (t : ℕ) :
    N.extrinsic e K σ p (N.scale d L) t = N.lift (N.decode id e K σ p L t) := by
  unfold extrinsic
  induction t with
  | zero => exact N.start_int p
  | succ t ih =>
    rw [decode,decode,ih,N.check_int]
    exact N.site_int e p L hd _

theorem fullVisible_int (hd : 0 < d) (y : N.Mail ℕ) (l : N.Loc) (j : N.P.VPort) :
    N.fullVisible BP.normalize (N.scale d L) (N.lift y) l j =
    BP.lift (N.fullVisible id L y l j) :=
  BP.site_int (N.P.read j) N.P.read (L l)
    (fun u ↦ y l u.1.1 true (u.1.2,u.2)) hd

theorem final_int (hd : 0 < d) (y : N.Mail ℕ) :
    N.finalSite BP.normalize e p (N.scale d L) (N.lift y) = N.lift (N.finalSite id e p L y) := by
  funext l i q a
  by_cases h : N.F.free l.1
  · cases q
    · simp only [finalSite,h,ite_true,Bool.false_eq_true,ite_false,lift]
      exact N.fullHidden_int e _ _ _ _
    simp only [finalSite,h,ite_true,lift]
    have he : N.screen e (N.scale d L) = N.scale d (N.screen e L) := by
      funext l u
      simp [screen,scale,mul_ite]
    rw [he]
    exact N.fullVisible_int (N.screen e L) hd _ _ _
  simp only [finalSite,h,ite_false,start_int,lift]

theorem posterior_int (hd : 0 < d) (t : ℕ) :
    N.posterior BP.normalize e K σ p (N.scale d L) t =
      N.lift (N.posterior id e K σ p L t) := by
  cases t with
  | zero => exact N.start_int p
  | succ t =>
    have he := N.integer e K σ p L hd t
    unfold extrinsic at he
    rw [posterior,posterior,he,N.check_int]
    exact N.final_int e p L hd _

def entries (r : N.Grid) (z : N.Loc → N.P.Alphabet) : N.Inputs ℕ :=
  fun l u ↦ (r u).count (z l)
def natDecide (x : N.Mail ℕ) := N.view (fun l i q a ↦ BP.hard (x l i q a))

omit [Fintype ι] [DecidableEq ι] in
theorem lifted_decision (x : N.Mail ℕ) : N.decide (N.lift x) = N.natDecide x := by
  simp only [decide,lift,BP.decide_lift,natDecide]

theorem grid_input (r : N.Grid) (z : N.Loc → N.P.Alphabet) :
    N.weights (N.testCh r) z = N.scale (N.denominator:ℝ)⁻¹ (N.entries r z) :=
  funext fun _l ↦ funext fun _u ↦ div_eq_inv_mul _ _

namespace Code
variable {N : Net ι} {M : ι → ℕ} (C : N.Code M)

def arithmetic (t : ℕ) (L : N.Inputs ℕ) : Payload M :=
  C.recover (N.natDecide (N.posterior id C.side C.K (N.syndrome C.K C.d) (N.pin C.d) L t))

theorem integer_receiver (t : ℕ) (r : N.Grid) (z : N.Loc → N.P.Alphabet) :
    C.receiver (N.testCh r) t z = C.arithmetic t (N.entries r z) := by
  have ht := N.posterior_int C.side C.K (N.syndrome C.K C.d) (N.pin C.d) (N.entries r z)
    (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N.denominator))) t
  exact congrArg (fun L ↦ C.recover (N.decide
    (N.posterior BP.normalize C.side C.K (N.syndrome C.K C.d) (N.pin C.d) L t))) (N.grid_input r z) |>.trans
      ((congrArg (fun v ↦ C.recover (N.decide v)) ht).trans
        (congrArg C.recover (N.lifted_decision _)))

end Code
end Net
end
end Capacity


