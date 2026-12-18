module
public import Bethe.BoostPay

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {c W δ ε a L : ℝ} {d r s k i j : ℕ} {P A : Paint} {Q : Palette} {T : Tree}
    {x y : T.V × Ω} (R : Boost W δ)

namespace Scope

def repaint (D : Scope) (P : Paint) := { D with P := P }

variable (D : Scope)

theorem edge_repaint (hW : T.Bounded W)
    (h : ∀ t ∈ Set.Icc (0:ℝ) W, A.mark (R.f t) = D.P.mark t) (n : ℕ)
    (x : T.V × Ω) (i : ℕ) :
    ((D.repaint A).scene (T.boost R).random n).edge x i =
    (D.scene T.random n).edge x i :=
  congrArg (fun m => D.tag n m (T.read x i)) (h _ ⟨T.hw _ _,hW.2.2 x.1 i⟩)

theorem node_repaint (hW : T.Bounded W)
    (h : ∀ t ∈ Set.Icc (0:ℝ) W, A.mark (R.f t) = D.P.mark t) (n r : ℕ)
    (x : T.V × Ω) :
    ((D.repaint A).scene (T.boost R).random n).node r x =
    (D.scene T.random n).node r x := by
  induction r generalizing x with
  | zero => exact congrArg number (Prod.ext (h _ ⟨T.hb _,hW.2.1 x.1⟩) rfl)
  | succ r ih =>
    exact Tree.Ink.step.mpr ⟨ih x,Equiv.refl _,fun i =>
      ⟨edge_repaint R D hW h n x i.val,ih (T.hop x i.val)⟩⟩

theorem view_repaint (hW : T.Bounded W)
    (h : ∀ t ∈ Set.Icc (0:ℝ) W, A.mark (R.f t) = D.P.mark t) (r : ℕ)
    (x : T.V × Ω) (i : ℕ) :
    (D.repaint A).view (T.boost R).random r x i = D.view T.random r x i :=
  Tree.Ink.face_iff.mpr ⟨edge_repaint R D hW h (D.bin (T.priority x i)) x i,
    .inl ⟨node_repaint R D hW h _ r x,node_repaint R D hW h _ r (T.hop x i)⟩⟩

end Scope

namespace Plan
variable (B : Plan)

def repaint (A : Paint) := { B with D := B.D.repaint A }

theorem prob_repaint (hW : T.Bounded W)
    (h : ∀ t ∈ Set.Icc (0:ℝ) W, A.mark (R.f t) = B.D.P.mark t)
    (x : T.V × Ω) (i : ℕ) :
    (B.repaint A).prob (T.boost R).random x i = B.prob T.random x i :=
  congrArg B.f (B.D.view_repaint R hW h B.r x i)

def back (B : Plan) := B.repaint (B.D.P.pre R.f R.hm)

theorem prob_back (hW : T.Bounded W) (x : T.V × Ω) (i : ℕ) :
    (B.back R).prob T.random x i = B.prob (T.boost R).random x i :=
  congrArg B.f (Scope.view_repaint R (B.D.repaint (B.D.P.pre R.f R.hm)) (A:=B.D.P)
    hW (fun _ _ => rfl) B.r x i).symm

def use (T : Tree) (ha : 0 < a) : T.Decision where
  p x i := if T.w x.1 i < a then 0 else B.prob T.random x i
  unit x i := by split; exact ⟨le_rfl,zero_le_one⟩;exact B.unit _
  zero x i he := by rw [he,ite_eq_left ha]
  meas i := Measurable.ite (measurableSet_lt ((T.mw i).comp measurable_fst) measurable_const)
    measurable_const (B.prob_meas T.random i)
  symm x i hi := by
    change (if T.w (T.move x.1 i) (T.back x.1 i) < a then 0 else
        B.prob T.random (T.seeds.move x i) (T.seeds.back x i)) = _
    rw [show T.w _ _ = _ from T.same _ _ hi,B.prob_rev T.random (v:=x) hi]

theorem use_pay (ha : 0 < a) (hW : T.Bounded W) (x : T.V × Ω) (i : ℕ) :
    |(B.use T ha).pay x i| ≤ edgeBound W a :=
  reward_cut_bound ha (T.hw _ _) (hW.2.2 _ _) (B.unit _)

theorem use_int (ha : 0 < a) (hW : T.Bounded W) (hd : T.Cap d) :
    (B.use T ha).finiteScore := by
  refine int_bound (T.seeds.mstar (B.use T ha).mpay) (L:=d*edgeBound W a) fun x => ?_
  exact (T.seeds.star_bound (fun i _ => B.use_pay ha hW x i)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd x.1)) (edgeBound_nn hW.1 _))

end Plan
end
end Bethe
