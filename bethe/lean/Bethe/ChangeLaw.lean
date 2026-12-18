module
public import Bethe.LocalValueLimit

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


def Paint.join (P R : Paint) : Paint where
  mark x := number (P.mark x,R.mark x)
  meas := meas_discrete number (P.meas.prodMk R.meas)
  small := ((P.small.prod R.small).image number).subset (by
    rintro _ ⟨x,rfl⟩;exact ⟨_,⟨Set.mem_range_self _,Set.mem_range_self _⟩,rfl⟩)

def Paint.pre (P : Paint) (g : ℝ → ℝ) (hg : Measurable g) : Paint :=
  ⟨_,P.meas.comp hg,P.small.subset (Set.range_comp_subset_range _ _)⟩

namespace Tree
variable {T S : Tree} {P : Paint} {U : ℕ → Tree} {c W δ ε s t : ℝ} {d r : ℕ} {Q : Palette}
    {v : T.V} {u : S.V}


theorem code_map {R : Paint} (hg : ∀ x y, P.mark x = P.mark y → R.mark x = R.mark y)
    (h : T.code P r v = S.code P r u) : T.code R r v = S.code R r u := by
  induction r generalizing v u with
  | zero => exact congrArg number (Prod.ext (hg _ _ (code_base h).1) (code_base h).2)
  | succ r ih =>
    obtain ⟨h₀,e,he⟩ := code_step.mp h
    exact code_intro (ih h₀) e (fun i => hg _ _ (he i).1) (fun i => ih (he i).2)

theorem left_code {R : Paint} (h : T.code (P.join R) r v = S.code (P.join R) r u) :
    T.code P r v = S.code P r u :=
  code_map (fun _ _ e => (Prod.mk.inj (number_inj e)).1) h

theorem right_code {R : Paint} (h : T.code (P.join R) r v = S.code (P.join R) r u) :
    T.code R r v = S.code R r u :=
  code_map (fun _ _ e => (Prod.mk.inj (number_inj e)).2) h

def paintShift (P : Paint) (t : ℝ) := P.join (P.pre (·+t) (measurable_id.add_const t))

theorem code_field (ht : 0 ≤ t)
    (h : T.code (paintShift P t) r v = S.code (paintShift P t) r u) :
    (T.field t ht).code P r v = (S.field t ht).code P r u := by
  induction r generalizing v u with
  | zero => exact congrArg number (Prod.ext (code_base (right_code h)).1 (code_base h).2)
  | succ r ih =>
    obtain ⟨h₀,e,he⟩ := code_step.mp h
    exact code_intro (ih h₀) e (fun i => (Prod.mk.inj (number_inj (he i).1)).1) (fun i => ih (he i).2)

theorem Same.integral (h : T.Same S) {H : Tree → Prop} (hT : H T) (hS : H S)
    (P : Paint) (r : ℕ) (F : ∀ (T : Tree), H T → T.V → ℝ)
    {C : ℝ} (hb : ∀ T h v, |F T h v| ≤ C)
    (he : ∀ (T S : Tree) h h' v u, T.code P r v = S.code P r u → F T h v = F S h' u) :
    (∫ v, F T hT v ∂T.μ) = ∫ u, F S hS u ∂S.μ := by
  obtain ⟨f,hf,hh⟩ := represent (r:=r) H (max C 0) (le_max_right _ _) F
    (fun _ _ _ => (hb _ _ _).trans (le_max_left _ _)) he
  simp only [hh]
  exact h.bounded P r f hf

theorem Same.field (h : T.Same S) (ht : 0 ≤ t) : (T.field t ht).Same (S.field t ht) := by
  intro P r f hf
  exact h.integral (H:=fun _ => True) trivial trivial (paintShift P t) r
    (fun S _ u => f ((S.field t ht).code P r u)) (fun _ _ _ => hf _)
    (fun _ _ _ _ _ _ e => congrArg f (code_field ht e))

theorem Same.cut (h : T.Same S) (d : ℕ) : (T.cut d).Same (S.cut d) := by
  intro P r f hf
  exact h.integral (H:=fun _ => True) trivial trivial P (r+1)
    (fun S _ u => f ((S.cut d).code P r u)) (fun _ _ _ => hf _)
    (fun _ _ _ _ _ _ e => congrArg f (code_cut d e))

theorem Same.best (h : T.Same S) (hc : 0 < c) (hW : T.Bounded W) (hs : S.Bounded W)
    (hd : T.Cap d) (hd' : S.Cap d) : T.best c = S.best c :=
  tendsto_nhds_unique ((h.local_const W).best hc hW hd (fun _ => hs) (fun _ => hd')) tendsto_const_nhds

/-- A single invariant local trial, valid on every rooted law. -/
structure Rule (c : ℝ) where
  run : ∀ T : Tree, T.V → ℝ
  ok : ∀ T v, Allowed c (run T v)
  P : Paint
  r : ℕ
  agree : ∀ {T S : Tree} {v : T.V} {u : S.V}, T.code P r v = S.code P r u → run T v = run S u

namespace Rule
variable (F : Rule c)

theorem trial (T : Tree) : T.Trial c (F.run T) :=
  ⟨Known.m (T:=T) (P:=F.P) (r:=F.r) (fun _ _ e => F.agree e),F.ok T⟩

def onCut (d : ℕ) : Rule c where
  run T := F.run (T.cut d)
  ok T := F.ok (T.cut d)
  P := F.P
  r := F.r+1
  agree e := F.agree (code_cut d e)

def shift (ht : 0 ≤ t) : Rule c where
  run T := F.run (T.field t ht)
  ok T := F.ok (T.field t ht)
  P := paintShift F.P t
  r := F.r
  agree e := F.agree (code_field ht e)

theorem approx (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε) :
    ∃ F : Rule c, T.best c - ε < T.value c (F.run T) := by
  obtain ⟨P,r,x,hx,hg,hl⟩ := local_approx hc hW hd hε
  obtain ⟨f,hf⟩ := hg.factor
  let g (j : ℕ) := if Allowed c (f j) then f j else 1
  have hg' (j : ℕ) : Allowed c (g j) := by
    unfold g;split
    · assumption
    exact one_allowed hc
  let A : Rule c := ⟨fun S u => g (S.code P r u),fun _ _ => hg' _,P,r,fun h => congrArg g h⟩
  have ha : A.run T = x := by
    funext v
    change (if Allowed c (f _) then f _ else 1) = x v
    rw [← hf v,ite_eq_left (hx.ok v)]
  exact ⟨A,ha.symm ▸ hl⟩

end Rule
end Tree
end
end Bethe
