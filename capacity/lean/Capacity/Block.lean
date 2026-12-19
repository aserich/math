module

public import Capacity.Realize
public import Capacity.Decay

/-! Block error for every visible and punctured bit, averaged over
keys and independent hidden labels. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0
theorem flag_one {p : Prop} (hp : p) : flag p = 1 := by simp [flag,hp]
theorem flag_zero {p : Prop} (hp : ¬p) : flag p = 0 := by simp [flag,hp]
@[simp] theorem flag_false : flag False = 0 := flag_zero id
theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag;split <;> norm_num
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag;split <;> norm_num
theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_one hp,flag_one (h hp)]
  rw [flag_zero hp]
  exact flag_nn _

theorem flag_any {I : Type} [Fintype I] (p : I → Prop) :
    flag (∃ i,p i) ≤ ∑ i,flag (p i) := by
  by_cases h : ∃ i,p i
  · rw [flag_one h]
    obtain ⟨i,hi⟩ := h
    exact (flag_one hi).symm.le.trans (single_le_sum (f:=fun i ↦ flag (p i))
      (fun _ _ ↦ flag_nn _) (mem_univ i))
  rw [flag_zero h]
  exact sum_nonneg fun _ _ ↦ flag_nn _

theorem flag_fun {I : Type} [Fintype I] {A : I → Type} (x y : ∀ i,A i) :
    flag (x ≠ y) ≤ ∑ i,flag (x i ≠ y i) :=
  (flag_mono (fun h ↦ not_forall.mp (mt funext h))).trans (flag_any _)

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)

omit [DecidableEq ι] in
theorem union_all (w : N.Sheet) (x : N.Mail ℝ) :
    flag (N.decide x ≠ w) ≤ ∑ l,∑ i,∑ q,∑ a,BP.loss (N.tapped w l i q a,x l i q a) := by
  let v : N.Edges B₂ := fun l i q a ↦ Ch.decideBit (x l i q a)
  have he : N.decide x ≠ w → v ≠ N.tapped w := fun hn h ↦
    hn ((congrArg N.view h).trans (N.view_bits w))
  refine (flag_mono he).trans ((flag_fun _ _).trans (sum_le_sum fun l _ ↦ ?_))
  refine (flag_fun _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (flag_fun _ _).trans (sum_le_sum fun q _ ↦ ?_)
  refine (flag_fun _ _).trans (sum_le_sum fun a _ ↦ ?_)
  unfold BP.loss flag v
  exact le_of_eq (by simp)

theorem exact_edge (t : ℕ) (ht : 4*t ≤ N.depth) (l : N.Loc) (i : ι) (q : Bool) :
    (∑ a,(N.space Q).E fun x ↦ BP.loss (N.mark Q t l i q a x)) =
    16*(N.P.n i:ℝ)*(N.P.ring Q N.F t l.1 i q).mistake := by
  rw [← Ch.marked_loss,← N.marked_mean Q,N.P.uniform_label]
  exact Fintype.sum_congr _ _ fun a ↦ (N.exact_tree Q t ht l i q a).eq BP.loss

def rawError (t : ℕ) (x : N.World Q) : ℝ :=
  flag (N.decide (N.sent Q t x) ≠ N.sheet Q x)

theorem total_bound {δ : ℝ} {J T : ℕ} (hs : N.P.Steps δ N.F.w N.F.L J T)
    (hm : N.P.Meets Q δ) (s : ℕ) (ht : 4*(T+s) ≤ N.depth) :
    (N.space Q).E (fun x ↦ ∑ l,∑ i,∑ q,∑ a,BP.loss (N.mark Q (T+s) l i q a x)) ≤
    Fintype.card N.Loc * (N.P.C * (tailZ s/2)) := by
  simp only [FD.sum]
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro l _
  unfold Layout.C
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  change ((∑ a,(N.space Q).E fun x ↦ BP.loss (N.mark Q (T+s) l i true a x)) +
    (∑ a,(N.space Q).E fun x ↦ BP.loss (N.mark Q (T+s) l i false a x))) ≤ _
  rw [N.exact_edge Q _ ht,N.exact_edge Q _ ht]
  have h (q : Bool) : (N.P.ring Q N.F (T+s) l.1 i q).mistake ≤ tailZ s/2 :=
    (Ch.mistake_bound _).trans
      (div_le_div_of_nonneg_right (N.P.decay Q N.F hs hm s l.1 i q) (by norm_num))
  exact (add_le_add (mul_le_mul_of_nonneg_left (h true) (by positivity))
    (mul_le_mul_of_nonneg_left (h false) (by positivity))).trans_eq (by ring)

theorem block_bound {δ : ℝ} {J T : ℕ} (hs : N.P.Steps δ N.F.w N.F.L J T)
    (hm : N.P.Meets Q δ) (s : ℕ) (ht : 4*(T+s) ≤ N.depth) :
    (N.space Q).E (N.rawError Q (T+s)) ≤
    Fintype.card N.Loc * (N.P.C * (tailZ s/2)) := by
  exact ((N.space Q).mono (fun x ↦ N.union_all (N.sheet Q x) (N.sent Q (T+s) x))).trans
    (N.total_bound Q hs hm s ht)

end Net
end
end Capacity
