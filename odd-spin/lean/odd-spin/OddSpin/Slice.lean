module
public import OddSpin.ColumnBudget

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Slice variation in a single attachment height

At each level the partition switches once, irrespective of ties. The
cost of joining all children at the switch is paid by their conditional
variances. This avoids a decomposition into labeled topologies.
-/

open Set
variable {T U : Shape} {n i : ℕ} {ms : List ℝ} {m u s t : ℝ} {S : Team} {W : ℝ → Shape}

def Slice (T U : Shape) (W : ℝ → Shape) :=
  ∀ t m i j, (m ≤ W t i j ↔ if m≤t then m ≤ U i j else m ≤ T i j)

lemma Levels.base (h : Levels u ms) : ∀ m ∈ ms, u ≤ m := by
  induction ms generalizing u with
  | nil => simp
  | cons v ms ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl|h'
    · exact h.1
    exact h.1.trans (ih h.2 m h')

lemma low_read (x : Spin ms) (hw : Slice T U W) (hm : Levels m ms) (ht : t < m)
    (S : Team) : readout x (W t) S = readout x T S := by
  refine test_congr x (fun a ha i _ j _ => ?_) fun _ _ _ => rfl
  rw [hw,ite_eq_right (ht.trans_le (hm.base _ ha)).not_ge]

lemma high_read (x : Spin (m::ms)) (hw : Slice T U W) (ht : m≤t) (S : Team) :
    readout x (W t) S =
      ∏ B ∈ parts U m S, (kids x).avg (fun y => readout y (W t) B) := by
  rw [read_node]
  rw [cell_level (m:=m) (u:=m) (U:=U) (T:=W t) (S:=S)
    (by intro i hi j hj; rw [hw,ite_eq_left ht])]

def account (T U : Shape) (t : ℝ) : {ms : List ℝ} → Spin ms → Team → ℝ
  | [],_,_ => 0
  | m::_,x,S =>
    (if m≤t then jumpCost x T U S else 0) +
    ∑ B ∈ parts U m S, (kids x).avg (fun y => account T U t y B)

lemma avg_nn' {X : Type} (μ : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ μ.avg f :=
  (μ.const 0).symm.le.trans (μ.mono fun _ => h _)

lemma account_nn (T U : Shape) (t : ℝ) (x : Spin ms) (S : Team) :
    0 ≤ account T U t x S := by
  induction ms generalizing S with
  | nil => exact le_rfl
  | cons m ms ih =>
    rw [account]
    exact add_nonneg (by split; exacts [abs_nonneg _,le_rfl])
      (Finset.sum_nonneg fun _ _ => avg_nn' _ fun _ => ih _ _)

lemma cost_le (h : Valid n T) (g : Valid n U) (le : T ≤ U) (t : ℝ) (x : Spin ms)
    (hu : Levels u ms) (hs : smallSet n S) :
    account T U t x S ≤ balance n x T S := by
  induction ms generalizing u S with
  | nil => simp [account,balance,credit]
  | cons m ms ih =>
    rw [account]
    apply le_trans _ (jump_budget x h g le hu.2 hs)
    exact add_le_add (by split; exacts [le_rfl,abs_nonneg _])
      (Finset.sum_le_sum fun _ hb => Law.mono _ fun _ => ih _ hu.2 (hs.sub (part_sub hb)))

theorem slice_variation (hw : Slice T U W) (hst : s ≤ t)
    (x : Spin ms) (hu : Levels u ms) (S : Team) :
    |readout x (W t) S - readout x (W s) S| ≤
      account T U t x S - account T U s x S := by
  induction ms generalizing u S with
  | nil => simp [readout,test,account]
  | cons m ms ih =>
    let V (t : ℝ) := ∏ B ∈ parts U m S, (kids x).avg (fun y => readout y (W t) B)
    let A (t : ℝ) := ∑ B ∈ parts U m S, (kids x).avg (fun y => account T U t y B)
    have h : |V t - V s| ≤ A t - A s := by
      refine (product_gap (S:=parts U m S) (fun B _ => avg_le (kids x) (fun y => read_bd y (W t) B))
        (fun B _ => avg_le (kids x) (fun y => read_bd y (W s) B))).trans ?_
      rw [show A t - A s =
        ∑ B ∈ parts U m S, ((kids x).avg (fun y => account T U t y B) -
          (kids x).avg (fun y => account T U s y B)) from (Finset.sum_sub_distrib _ _).symm]
      refine Finset.sum_le_sum fun B _ => ?_
      rw [←Law.sub,←Law.sub]
      exact avg_abs _ fun y => ih y hu.2 B
    rw [account,account]
    rcases lt_or_ge t m with hl|hl
    · have hh := hst.trans_lt hl
      have he (r : ℝ) (hr : r<m) : readout x (W r) S = readout x T S :=
        low_read x hw ⟨le_rfl,hu.2⟩ hr S
      rw [he t hl,he s hh,sub_self,abs_zero,ite_eq_right hl.not_ge,ite_eq_right hh.not_ge,
        zero_add,zero_add]
      exact (abs_nonneg _).trans h
    rw [high_read x hw hl,ite_eq_left hl]
    rcases lt_or_ge s m with hs|hs
    · have he : readout x (W s) S = readout x T S := low_read x hw ⟨le_rfl,hu.2⟩ hs S
      rw [he,ite_eq_right hs.not_ge,zero_add,add_sub_assoc]
      apply (abs_sub_le _ (V s) _).trans
      have hc : |V s - readout x T S| = jumpCost x T U S := by
        simp only [V,jumpCost,low_read _ hw hu.2 hs,abs_sub_comm]
      exact (add_le_add h hc.le).trans_eq (add_comm _ _)
    rw [high_read x hw hs,ite_eq_left hs,add_sub_add_left_eq_sub]
    exact h


end
end OddSpin.Layer
