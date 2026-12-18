module
public import Bethe.OrderRadius

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {v : T.V} {u : S.V} {i j r k s : ℕ} {P : Paint} {Q : Palette}
  {c W δ : ℝ} {d : ℕ}


/-- A countable observation of the input of a local order rule. A
priority bin is ordered. Tosses in the central bin are masked as well
as all later ones. Arbitrarily fine bins are allowed. -/
structure Scope where
  P : Paint
  bin : ℝ → ℕ
  mono : Monotone bin
  mb : Measurable bin
  coin : ℝ → ℕ
  mc : Measurable coin

namespace Scope
variable (D : Scope) (X : T.Decor) (Y : S.Decor)

def tag (n a : ℕ) (z : Pair) :=
  number (a,D.bin z.1,if D.bin z.1 < n then D.coin z.2 + 1 else 0)

def scene (n : ℕ) := X.ink D.P (D.tag n)

def view (r : ℕ) (v : T.V) (i : ℕ) :=
  (D.scene X (D.bin (X.tag v i).1)).face r v i

theorem tag_meas (n : ℕ) : Measurable (Function.uncurry (D.tag n)) := by
  have ht : Measurable (fun z : ℕ × Pair => D.bin z.2.1) :=
    D.mb.comp (measurable_fst.comp measurable_snd)
  exact meas_discrete number (measurable_fst.prodMk (ht.prodMk
    (Measurable.ite (measurableSet_lt ht measurable_const)
      ((D.mc.comp (measurable_snd.comp measurable_snd)).add_const 1) measurable_const)))

theorem scene_meas (n : ℕ) : (D.scene X n).measurable := X.ink_meas _ _ (D.tag_meas n)

theorem view_meas (r i : ℕ) : Measurable fun v => D.view X r v i :=
  meas_select (f:=fun v n => (D.scene X n).face r v i) (fun n => (D.scene_meas X n).face r i)
    (D.mb.comp (X.meas i).fst)

theorem view_rev (r : ℕ) (hi : i ∈ T.ports v) :
    D.view X r (T.move v i) (T.back v i) = D.view X r v i := by
  rw [view,view,show X.tag _ _ = _ from X.symm _ _ hi,Tree.Ink.face_rev _ _ hi]

variable {X Y}

theorem view_iff :
    D.view X r v i = D.view Y r u j ↔ D.bin (X.tag v i).1 = D.bin (Y.tag u j).1 ∧
      (D.scene X (D.bin (X.tag v i).1)).face r v i =
        (D.scene Y (D.bin (X.tag v i).1)).face r u j := by
  have hh (h : D.view X r v i = D.view Y r u j) :
      D.bin (X.tag v i).1 = D.bin (Y.tag u j).1 := by
    have he := (Tree.Ink.face_iff.mp h).1
    dsimp only [scene,Tree.Decor.ink,tag] at he
    exact (Prod.mk.inj (Prod.mk.inj (number_inj he)).2).1
  constructor
  · intro h
    exact ⟨hh h,by rw [hh h];unfold view at h;rw [hh h] at h;exact h⟩
  rintro ⟨e,h⟩
  rw [view,view,← e];exact h

theorem view_smaller (h : D.view X r v i = D.view Y r u j) (hs : s ≤ r) :
    D.view X s v i = D.view Y s u j :=
  D.view_iff.mpr ⟨(D.view_iff.mp h).1,Tree.Ink.face_smaller (D.view_iff.mp h).2 hs⟩

end Scope

/-- A finite-output rule on a countable observation. -/
structure Plan where
  D : Scope
  r : ℕ
  f : ℕ → ℝ
  unit : ∀ i, UnitProb (f i)
  small : (Set.range f).Finite

namespace Plan
variable (B : Plan) (X : T.Decor)

def prob (v : T.V) (i : ℕ) := B.f (B.D.view X B.r v i)
def fired (v : T.V) (i : ℕ) := (X.tag v i).2 ≤ B.prob X v i
def pay (v : T.V) (i : ℕ) := reward (T.w v i) (B.prob X v i)

theorem prob_meas (i : ℕ) : Measurable fun v => B.prob X v i :=
  meas_discrete _ (B.D.view_meas X B.r i)

theorem fired_meas (i : ℕ) : MeasurableSet {v | B.fired X v i} :=
  measurableSet_le (X.meas i).snd (B.prob_meas X i)

theorem prob_rev (hi : i ∈ T.ports v) :
    B.prob X (T.move v i) (T.back v i) = B.prob X v i :=
  congrArg B.f (B.D.view_rev X _ hi)

theorem fired_rev (hi : i ∈ T.ports v) :
    B.fired X v i ↔ B.fired X (T.move v i) (T.back v i) := by
  rw [fired,fired,B.prob_rev X hi,show X.tag _ _ = _ from X.symm _ _ hi]

def mask : T.Mask := ⟨B.fired X,B.fired_meas X,fun _ _ h => B.fired_rev X h⟩

theorem pay_meas (i : ℕ) : Measurable (fun v => B.pay X v i) := by
  unfold pay reward h
  have hp := B.prob_meas X i
  have hw := T.mw i
  fun_prop

def point (c : ℝ) (k : ℕ) (v : T.V) :=
  T.b v + (B.mask X).tree.localBonus c k v + T.star (B.pay X) v / 2

theorem point_meas (c : ℝ) (k : ℕ) : Measurable (B.point X c k) :=
  (T.mb.add ((B.mask X).tree.bonus_meas c k)).add ((T.mstar (B.pay_meas X)).div_const _)

end Plan
end
end Bethe
