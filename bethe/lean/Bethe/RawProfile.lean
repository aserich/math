module
public import Bethe.RawTheorem
public import Bethe.RawBorel

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {m n r s : ℕ} {P Q : Paint}

theorem mcode (P : Paint) (r i : ℕ) : Measurable fun a : Net c W => a.code P r i := by
  induction r generalizing i with
  | zero => exact meas_discrete number ((P.meas.comp (mb i)).prodMk
      (meas_discrete Finset.card (mnear i)))
  | succ r ih =>
    exact meas_bag (f:=fun (a : Net c W) j => (P.mark (a.w i j),a.code P r j))
      (mnear i) (ih i) (fun j => (P.meas.comp (mw i j)).prodMk (ih j))

theorem code_step :
    a.code P (r+1) i = b.code P (r+1) j ↔ a.code P r i = b.code P r j ∧
      ∃ e : ↥(a.near i) ≃ ↥(b.near j), ∀ k,
      P.mark (a.w i k.val) = P.mark (b.w j (e k).val) ∧
      a.code P r k.val = b.code P r (e k).val := by
  rw [code,code,number_inj.eq_iff,Prod.mk.injEq,bag_equiv]
  simp only [Prod.mk.injEq]

theorem code_mono (h : a.code P r i = b.code P r j) (hs : s ≤ r) :
    a.code P s i = b.code P s j := by
  induction hs with
  | refl => exact h
  | step _ ih => exact ih (code_step.mp h).1

theorem code_base (h : a.code P r i = b.code P r j) :
    P.mark (a.b i) = P.mark (b.b j) ∧ (a.near i).card = (b.near j).card :=
  Prod.mk.inj (number_inj (code_mono h (Nat.zero_le _)))

theorem code_map (h : a.code P r i = b.code P r j)
    (he : ∀ x y, P.mark x = P.mark y → Q.mark x = Q.mark y) :
    a.code Q r i = b.code Q r j := by
  induction r generalizing i j with
  | zero =>
    have hh := code_base h
    exact congrArg number (Prod.ext (he _ _ hh.1) hh.2)
  | succ r ih =>
    obtain ⟨h,e,hh⟩ := code_step.mp h
    exact code_step.mpr ⟨ih h,e,fun k => ⟨he _ _ (hh k).1,ih (hh k).2⟩⟩

/-- A nested sequence of finite partitions with vanishing mesh. -/
structure Lens (W : ℝ) where
  P : ℕ → Paint
  finer : ∀ {m n : ℕ}, m ≤ n → ∀ x y, (P n).mark x = (P n).mark y → (P m).mark x = (P m).mark y
  fine : ∀ n, (P n).Fine W (Tree.bias n)

namespace Lens
variable (D : Lens W)

def profile (a : Net c W) (i : ℕ) (n : ℕ) := a.code (D.P n) n i

def face (a : Net c W) (i j : ℕ) := (a.w i j,D.profile a j)

def signature (e : Pair c W) : Signature := fun n =>
  number (D.profile e.1.1 e.1.2 n,(D.P n).mark (e.1.1.w e.1.2 e.2),D.profile e.1.1 e.2 n)

theorem mprofile (i n : ℕ) : Measurable fun a : Net c W => D.profile a i n :=
  mcode _ _ _

theorem msig : Measurable (D.signature (c:=c)) := by
  apply Measurable.of_eval
  intro n
  refine meas_select (f:=fun (e : Pair c W) j => D.signature (e.1,j) n) (fun j => ?_)
    measurable_snd
  refine meas_select (f:=fun (e : Pair c W) i => D.signature ((e.1.1,i),j) n)
    (fun i => ?_) measurable_fst.snd
  exact meas_discrete number (((D.mprofile i n).comp measurable_fst.fst).prodMk
    (((D.P n).meas.comp ((mw i j).comp measurable_fst.fst)).prodMk
      ((D.mprofile j n).comp measurable_fst.fst)))

variable {D} {x y : ℝ}

theorem identify (hx : x ∈ Set.Icc 0 W) (hy : y ∈ Set.Icc 0 W)
    (h : ∀ n, (D.P n).mark x = (D.P n).mark y) : x = y := by
  by_contra he
  obtain ⟨n,hn⟩ := (Tree.bias_lim.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr he)))).exists
  exact (D.fine n _ hx _ hy (h n)).asymm hn

theorem field (h : D.profile a i = D.profile b j) : a.b i = b.b j :=
  identify (D:=D) (a.hb _) (b.hb _) (fun n => (code_base (congrFun h n)).1)

theorem aligned (h : D.profile a i = D.profile b j) :
    ∃ e : ↥(a.near i) ≃ ↥(b.near j), ∀ k, D.face a i k.val = D.face b j (e k).val := by
  let Q (e : ↥(a.near i) ≃ ↥(b.near j)) (n : ℕ) := ∀ k,
    (D.P (n+1)).mark (a.w i k.val) = (D.P (n+1)).mark (b.w j (e k).val) ∧
    a.code (D.P (n+1)) n k.val = b.code (D.P (n+1)) n (e k).val
  have hh : ∃ᶠ n in atTop, ∃ e, Q e n :=
    (Eventually.of_forall fun n => (code_step.mp (congrFun h (n+1))).2).frequently
  obtain ⟨e,he⟩ := frequently_exists.mp hh
  refine ⟨e,fun k => Prod.ext (identify (D:=D) (a.hw _ _) (b.hw _ _) ?_) (funext fun m => ?_)⟩
  · intro m
    obtain ⟨n,hn,hm⟩ := (he.and_eventually (eventually_ge_atTop m)).exists
    exact D.finer (Nat.le_succ_of_le hm) _ _ (hn k).1
  obtain ⟨n,hn,hm⟩ := (he.and_eventually (eventually_ge_atTop m)).exists
  exact code_map (code_mono (hn k).2 hm) (D.finer (Nat.le_succ_of_le hm))

theorem pinned (h : D.profile a i = D.profile b j) {s : ↥(a.near i)} {t : ↥(b.near j)}
    (he : D.face a i s.val = D.face b j t.val) :
    ∃ e : ↥(a.near i) ≃ ↥(b.near j), e s = t ∧
      ∀ k, D.face a i k.val = D.face b j (e k).val := by
  obtain ⟨e,hh⟩ := aligned h
  exact Tree.Ball.pin_pair (fun k : a.near i => D.face a i k.val)
    (fun l : b.near j => D.face b j l.val) e s t hh he

end Lens
end
end Bethe.Net
