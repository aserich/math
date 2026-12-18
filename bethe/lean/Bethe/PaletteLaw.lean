module
public import Bethe.PaletteControl

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {T : Bethe.Tree} {X : Type} [Fintype X] [DecidableEq X] {w W ε : ℝ} {d : ℕ}
omit [DecidableEq X] in
theorem subadd {r : X × X → ℝ} (h : Law r) : ent r ≤ ent (rows r) + ent (cols r) := by
  let z : Dist (X × X) := ⟨r,h.nn,h.tot⟩
  let p : Dist X := ⟨rows r,h.row.nn,h.row.tot⟩
  let q : Dist X := ⟨cols r,h.col.nn,h.col.tot⟩
  have hr (x : X × X) : 0 < z x → 0 < p x.1 ∧ 0 < q x.2 := by
    rintro hx
    exact ⟨lt_of_lt_of_le hx (single_le_sum (f:=fun i => r (x.1,i)) (fun _ _ => h.nn _)
      (mem_univ x.2)),lt_of_lt_of_le hx (single_le_sum (f:=fun i => r (i,x.2))
        (fun _ _ => h.nn _) (mem_univ x.1))⟩
  refine (z.support_cross (p.prod q) (fun x hx => mul_pos (hr x hx).1 (hr x hx).2)).trans_eq ?_
  refine (z.support_eq (g:=fun x => -log (p x.1) + -log (q x.2) - 0) ?_).trans ?_
  · intro x hx
    rw [Dist.prod_apply,log_mul (hr x hx).1.ne' (hr x hx).2.ne'];ring
  exact (regroup r (fun i => -log (p i)) (fun i => -log (q i)) 0 h.row.tot).trans
    (by simp [p,q,ent,gain,negMulLog])

theorem edge_nonpos {r : X × X → ℝ} (h : Law r) (hw : 0 ≤ w) : edge w r ≤ 0 := by
  have ha : gain r (equal w) ≤ log (1+w) := by
    refine (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
      (show equal w i ≤ log (1+w) from ?_) (h.nn i))).trans_eq ?_
    · unfold equal;split
      · exact le_rfl
      exact log_nonneg (by linarith)
    rw [← sum_mul,h.tot,one_mul]
  unfold edge;linarith only [ha,subadd h]

structure Decor (T : Bethe.Tree) (p : T.V → X → ℝ) (r : T.V → ℕ → X × X → ℝ) : Prop where
  mp : ∀ a, Measurable (fun v => p v a)
  mr : ∀ i a, Measurable (fun v => r v i a)
  law : ∀ v, Law (p v)
  joint : ∀ v, ∀ i ∈ T.ports v, Law (r v i)
  left : ∀ v, ∀ i ∈ T.ports v, rows (r v i) = p v
  right : ∀ v, ∀ i ∈ T.ports v, cols (r v i) = p (T.move v i)
  flip : ∀ v, ∀ i ∈ T.ports v, ∀ a b, r v i (a,b) = r (T.move v i) (T.back v i) (b,a)

variable (T) (a : X) (p : T.V → X → ℝ) (r : T.V → ℕ → X × X → ℝ)
def node (v : T.V) := site a (T.b v) (p v)
def bond (v : T.V) (i : ℕ) := edge (T.w v i) (r v i)
def totalPay (v : T.V) := node T a p v + T.star (bond T r) v / 2
def payoffTree := extendedPair T.μ (node T a p) (T.star (bond T r))

variable {T p r} (h : Decor T p r)
include h

omit [DecidableEq X] in
theorem Decor.cut (d : ℕ) : Decor (T.cut d) p r :=
  ⟨h.mp,h.mr,h.law,fun v i hi => h.joint v i (T.cut_sub d v hi),
    fun v i hi => h.left v i (T.cut_sub d v hi),fun v i hi => h.right v i (T.cut_sub d v hi),
    fun v i hi => h.flip v i (T.cut_sub d v hi)⟩

theorem Decor.meas_node : Measurable (node T a p) := by
  change Measurable (fun x => site a (T.b x) (p x))
  have hn := (cont_site a).measurable.comp (T.mb.prodMk (show Measurable p from Measurable.of_eval h.mp))
  simpa only [node,bond,Function.comp_def,max_eq_right (T.hb _)] using hn

theorem Decor.meas_bond : Measurable (T.star (bond T r)) := by
  apply T.mstar
  intro i
  have hn := (cont_edge (X:=X)).measurable.comp ((T.mw i).prodMk (show Measurable (fun v => r v i) from Measurable.of_eval (h.mr i)))
  simpa only [node,bond,Function.comp_def,max_eq_right (T.hw _ _)] using hn

theorem Decor.nonpos (v : T.V) : T.star (bond T r) v ≤ 0 :=
  sum_nonpos fun i hi => edge_nonpos (h.joint v i hi) (T.hw v i)

theorem Decor.bounded (hd : T.Cap d) (hW : T.Bounded W) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ v, |node T a p v| ≤ A) ∧
      (∀ v, |T.star (bond T r) v| ≤ B) := by
  obtain ⟨A,_,ha,_,hA⟩ := control (f:=site a) (cont_site a) W zero_lt_one
  obtain ⟨B,_,hb,_,hB⟩ := control (f:=edge (X:=X)) cont_edge W zero_lt_one
  refine ⟨A,d*B,ha,by positivity,fun v => (hA _ ⟨T.hb v,hW.2.1 v⟩ _ (h.law v)).1,fun v => ?_⟩
  exact (star_bound (T:=T) (v:=v) (f:=bond T r) (L:=B) (fun i hi =>
    (hB _ ⟨T.hw v i,hW.2.2 v i⟩ _ (h.joint v i hi)).1)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) hb)
end
end Bethe.PaletteCount
